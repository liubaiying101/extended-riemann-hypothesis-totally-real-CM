module

public import Lib.BrumerStark.DyadicRibet.ComplexConstruction
public import Lib.BrumerStark.DyadicRibet.FormalMatrices
public import Lib.General.Groups.RationalGL2.ClebschGordan
public import Lib.General.Groups.RationalGL2.Main
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.LongExactSequence
import Lib.General.Groups.RationalGL2.KoszulBorelAcyclicity
import Lib.General.Groups.RationalGL2.MatrixGoodFiltration
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Matrix TensorProduct

namespace Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper

section BorelModules

universe u

variable (R : Type u) [CommRing R]

/-- The `2`-dimensional `B`-module `𝒱 := std|_B ⊗ χ(0, -1)` (`BS2` L738; in `RationalGL2`'s
upper-triangular Borel convention, `A := e₁ ⊗ 1` and `B := -e₀ ⊗ 1` satisfy `B`-weight
`twistChar 1 = χ(1, -1)` on `B` and `⋀² 𝒱 ≅ R(1)`). -/
def scriptV : RationalGL2.BMod R :=
  RationalGL2.tensorB R ((RationalGL2.resB R).obj (RationalGL2.stdObj R))
    (RationalGL2.charModule R 0 (-1))

/-- The dual `B`-module `𝒱∨ := std∨|_B ⊗ χ(0, 1)`. -/
def scriptVDual : RationalGL2.BMod R :=
  RationalGL2.tensorB R ((RationalGL2.resB R).obj (RationalGL2.stdDualObj R))
    (RationalGL2.charModule R 0 1)

/-- Iterated tensor power `Ad^{⊗ m}` as a rational `GL₂`-module (`BS2` L761, L764). -/
def adTensorPow : ℕ → RationalGL2.GL2Mod R
  | 0 => RationalGL2.trivialGL2 R
  | m + 1 => RationalGL2.tensorGL2 R (RationalGL2.adObj R) (adTensorPow m)

end BorelModules

lemma isGoodIntModule_of_finite {W : RationalGL2.GL2Mod ℤ}
    (hW : RationalGL2.IsGoodFiniteIntModule W) : RationalGL2.IsGoodIntModule W := by
  refine ⟨hW.1, PUnit, inferInstance, fun _ ↦ W, fun _ ↦ 𝟙 W, fun _ ↦ Function.injective_id, ?_,
    fun _ ↦ hW⟩
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨fun ⟨⟩ ↦ disjoint_bot_right.mono_right (iSup₂_le fun j hj ↦
    absurd (Subsingleton.elim j PUnit.unit) hj), ?_⟩
  have htop : LinearMap.range (RationalGL2.toGL2LinearMap ℤ (𝟙 W)) = ⊤ :=
    LinearMap.range_eq_top.mpr fun w ↦ ⟨w, rfl⟩
  simp [htop]

section BMonoidal
universe u
variable (R : Type u) [CommRing R]

def tensorBMap {A A' B B' : RationalGL2.BMod R} (f : A ⟶ A') (g : B ⟶ B') :
    RationalGL2.tensorB R A B ⟶ RationalGL2.tensorB R A' B' := by
  dsimp only [RationalGL2.tensorB]
  letI : TauCeti.Comodule R (RationalGL2.OB R) (A ⊗[R] B) := TauCeti.Comodule.tensor R _ A B
  letI : TauCeti.Comodule R (RationalGL2.OB R) (A' ⊗[R] B') := TauCeti.Comodule.tensor R _ A' B'
  exact TauCeti.ComoduleCat.ofHom R (RationalGL2.OB R) (TauCeti.Comodule.Hom.tensorMap f g)

def tensorBMapIso {A A' B B' : RationalGL2.BMod R} (e₁ : A ≅ A') (e₂ : B ≅ B') :
    RationalGL2.tensorB R A B ≅ RationalGL2.tensorB R A' B' where
  hom := tensorBMap R e₁.hom e₂.hom
  inv := tensorBMap R e₁.inv e₂.inv
  hom_inv_id := TauCeti.ComoduleCat.hom_ext R (RationalGL2.OB R) <|
    LinearMap.congr_fun <| TensorProduct.ext' fun a b ↦ by
      change e₁.inv (e₁.hom a) ⊗ₜ[R] e₂.inv (e₂.hom b) = a ⊗ₜ[R] b
      have h1 : e₁.inv (e₁.hom a) = a :=
        congrFun (congrArg (fun g : A ⟶ A ↦ (g : A → A)) e₁.hom_inv_id) a
      have h2 : e₂.inv (e₂.hom b) = b :=
        congrFun (congrArg (fun g : B ⟶ B ↦ (g : B → B)) e₂.hom_inv_id) b
      rw [h1, h2]
  inv_hom_id := TauCeti.ComoduleCat.hom_ext R (RationalGL2.OB R) <|
    LinearMap.congr_fun <| TensorProduct.ext' fun a b ↦ by
      change e₁.hom (e₁.inv a) ⊗ₜ[R] e₂.hom (e₂.inv b) = a ⊗ₜ[R] b
      have h1 : e₁.hom (e₁.inv a) = a :=
        congrFun (congrArg (fun g : A' ⟶ A' ↦ (g : A' → A')) e₁.inv_hom_id) a
      have h2 : e₂.hom (e₂.inv b) = b :=
        congrFun (congrArg (fun g : B' ⟶ B' ↦ (g : B' → B')) e₂.inv_hom_id) b
      rw [h1, h2]

def tensorBAssoc (A B C : RationalGL2.BMod R) :
    RationalGL2.tensorB R (RationalGL2.tensorB R A B) C ≅
      RationalGL2.tensorB R A (RationalGL2.tensorB R B C) := by
  dsimp only [RationalGL2.tensorB]
  exact TauCeti.ComoduleCat.isoOfLinearEquiv R (RationalGL2.OB R) (TensorProduct.assoc R A B C)
    (TensorProduct.ext' fun x c ↦ by
      induction x using TensorProduct.inductionOn with
      | add _ _ h₁ h₂ => simp only [TensorProduct.add_tmul, LinearMap.comp_apply, map_add, h₁, h₂]
      | tmul a b =>
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
          TauCeti.Comodule.tensor_coact, TauCeti.Comodule.tensorCoact_tmul]
        exact TauCeti.Comodule.tensorCombine_assoc _ _ _)

def tensorBComm (A B : RationalGL2.BMod R) :
    RationalGL2.tensorB R A B ≅ RationalGL2.tensorB R B A := by
  dsimp only [RationalGL2.tensorB]
  exact TauCeti.ComoduleCat.isoOfLinearEquiv R (RationalGL2.OB R) (TensorProduct.comm R A B)
    (TensorProduct.ext' fun a b ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
        TauCeti.Comodule.tensor_coact, TauCeti.Comodule.tensorCoact_tmul]
      exact TauCeti.Comodule.tensorCombine_comm _ _)

def tensorBRid (A : RationalGL2.BMod R) :
    RationalGL2.tensorB R A (RationalGL2.trivialB R) ≅ A := by
  dsimp only [RationalGL2.tensorB, RationalGL2.trivialB]
  letI : TauCeti.Comodule R (RationalGL2.OB R) R := TauCeti.Comodule.trivial
  exact TauCeti.ComoduleCat.isoOfLinearEquiv R (RationalGL2.OB R) (TensorProduct.rid R A)
    (TensorProduct.ext' fun a (r : R) ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.rid_tmul,
        TauCeti.Comodule.tensor_coact, TauCeti.Comodule.tensorCoact_tmul,
        TauCeti.Comodule.trivial_coact_apply, TauCeti.Comodule.tensorCombine_rid, map_smul])

def tensorBFourSwap (A B C D : RationalGL2.BMod R) :
    RationalGL2.tensorB R (RationalGL2.tensorB R A B) (RationalGL2.tensorB R C D) ≅
      RationalGL2.tensorB R (RationalGL2.tensorB R A C) (RationalGL2.tensorB R B D) :=
  (tensorBAssoc R A B _).trans ((tensorBMapIso R (Iso.refl _)
    ((tensorBAssoc R B C D).symm.trans ((tensorBMapIso R (tensorBComm R B C) (Iso.refl _)).trans
      (tensorBAssoc R C B D)))).trans (tensorBAssoc R A C _).symm)

def charModuleMulIso (a₁ b₁ a₂ b₂ : ℤ) :
    RationalGL2.tensorB R (RationalGL2.charModule R a₁ b₁) (RationalGL2.charModule R a₂ b₂) ≅
      RationalGL2.charModule R (a₁ + a₂) (b₁ + b₂) := by
  dsimp only [RationalGL2.tensorB, RationalGL2.charModule]
  exact TauCeti.ComoduleCat.isoOfLinearEquiv R (RationalGL2.OB R) (TensorProduct.rid R R)
    (TensorProduct.ext' fun (r s : R) ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
        LinearMap.id_apply, TensorProduct.rid_tmul, TauCeti.Comodule.tensor_coact,
        TauCeti.Comodule.tensorCoact_tmul, TauCeti.Comodule.groupLike_coact_apply,
        TauCeti.Comodule.tensorCombine_tmul_tmul, RationalGL2.weightChar_add,
        GroupLike.val_mul, smul_eq_mul])

def charModuleZeroIso : RationalGL2.charModule R 0 0 ≅ RationalGL2.trivialB R := by
  dsimp only [RationalGL2.charModule, RationalGL2.trivialB]
  letI : TauCeti.Comodule R (RationalGL2.OB R) R := TauCeti.Comodule.trivial
  exact TauCeti.ComoduleCat.isoOfLinearEquiv R (RationalGL2.OB R) (LinearEquiv.refl R R)
    (LinearMap.ext fun (r : R) ↦ by simp [RationalGL2.weightChar_zero])

def resBTensorIso (A B : RationalGL2.GL2Mod R) :
    (RationalGL2.resB R).obj (RationalGL2.tensorGL2 R A B) ≅
      RationalGL2.tensorB R ((RationalGL2.resB R).obj A) ((RationalGL2.resB R).obj B) := by
  dsimp only [RationalGL2.resB, TauCeti.ComoduleCat.corestrict, RationalGL2.tensorGL2,
    RationalGL2.tensorB]
  letI : TauCeti.Comodule R (RationalGL2.OGL2 R) (A ⊗[R] B) := TauCeti.Comodule.tensor R _ A B
  refine TauCeti.ComoduleCat.isoOfLinearEquiv R (RationalGL2.OB R) (LinearEquiv.refl R (A ⊗[R] B))
    (TensorProduct.ext' fun (a : A) (b : B) ↦ ?_)
  simp only [LinearMap.comp_apply, LinearEquiv.refl_toLinearMap, TensorProduct.map_id,
    LinearMap.id_apply]
  exact (LinearMap.congr_fun (TauCeti.Comodule.corestrictCoact_eq_lTensor (M := A ⊗[R] B)
      (RationalGL2.gl2ToB R).hom.toCoalgHom) _).trans
    ((congrArg ((RationalGL2.gl2ToB R).hom.toLinearMap.lTensor (A ⊗[R] B))
      (TauCeti.Comodule.tensorCoact_tmul (R := R) (C := RationalGL2.OGL2 R) (M := A) (N := B)
        a b)).trans
      ((LinearMap.congr_fun (TauCeti.Comodule.lTensor_comp_tensorCombine (M := A) (N := B)
        (RationalGL2.gl2ToB R).hom.toAlgHom) _).trans
        ((congrArg (TauCeti.Comodule.tensorCombine (R := R) (C := RationalGL2.OB R))
          (congrArg₂ (· ⊗ₜ[R] ·)
            (LinearMap.congr_fun (TauCeti.Comodule.corestrictCoact_eq_lTensor (M := A)
              (RationalGL2.gl2ToB R).hom.toCoalgHom) a).symm
            (LinearMap.congr_fun (TauCeti.Comodule.corestrictCoact_eq_lTensor (M := B)
              (RationalGL2.gl2ToB R).hom.toCoalgHom) b).symm)).trans
          (TauCeti.Comodule.tensorCoact_tmul (R := R) (C := RationalGL2.OB R)
            (M := (RationalGL2.resB R).obj A) (N := (RationalGL2.resB R).obj B) a b).symm)))

def resBDetPowIso (m : ℤ) :
    (RationalGL2.resB R).obj (RationalGL2.detPowModule R m) ≅ RationalGL2.charModule R m m := by
  dsimp only [RationalGL2.resB, TauCeti.ComoduleCat.corestrict, RationalGL2.detPowModule,
    RationalGL2.charModule]
  letI : TauCeti.Comodule R (RationalGL2.OGL2 R) R :=
    TauCeti.Comodule.groupLike (RationalGL2.detGroupLike R ^ m)
  refine TauCeti.ComoduleCat.isoOfLinearEquiv R (RationalGL2.OB R) (LinearEquiv.refl R R)
    (LinearMap.ext fun (r : R) ↦ ?_)
  let f : RationalGL2.OGL2 R →* RationalGL2.OB R := (RationalGL2.gl2ToB R).hom.toMonoidHom
  have h1 : ((RationalGL2.detGroupLike R ^ m : GroupLike R (RationalGL2.OGL2 R)) :
        RationalGL2.OGL2 R) =
      ((GroupLike.toUnits R (RationalGL2.detGroupLike R) ^ m :
        (RationalGL2.OGL2 R)ˣ) : RationalGL2.OGL2 R) :=
    congrArg Units.val (map_zpow (GroupLike.toUnits R) (RationalGL2.detGroupLike R) m)
  have h2 : f ((GroupLike.toUnits R (RationalGL2.detGroupLike R) ^ m :
        (RationalGL2.OGL2 R)ˣ) : RationalGL2.OGL2 R) =
      ((Units.map f (GroupLike.toUnits R (RationalGL2.detGroupLike R)) ^ m :
        (RationalGL2.OB R)ˣ) : RationalGL2.OB R) := by
    rw [← map_zpow (Units.map f)]; rfl
  have h3 : Units.map f (GroupLike.toUnits R (RationalGL2.detGroupLike R)) =
      GroupLike.toUnits R (RationalGL2.weightChar R 1 1) :=
    Units.ext (RationalGL2.map_detGroupLike_gl2ToB R)
  have h4 : ((GroupLike.toUnits R (RationalGL2.weightChar R 1 1) ^ m :
        (RationalGL2.OB R)ˣ) : RationalGL2.OB R) =
      (RationalGL2.weightChar R m m : RationalGL2.OB R) := by
    rw [← congrArg Units.val (map_zpow (GroupLike.toUnits R) (RationalGL2.weightChar R 1 1) m)]
    have hpow : RationalGL2.weightChar R 1 1 ^ m = RationalGL2.weightChar R m m := by
      simp only [RationalGL2.weightChar, mul_zpow, zpow_one]
    rw [hpow]; rfl
  have hdet : (RationalGL2.gl2ToB R).hom ((RationalGL2.detGroupLike R ^ m :
        GroupLike R (RationalGL2.OGL2 R)) : RationalGL2.OGL2 R) =
      (RationalGL2.weightChar R m m : RationalGL2.OB R) :=
    (congrArg f h1).trans (h2.trans ((congrArg (fun u : (RationalGL2.OB R)ˣ ↦ (u ^ m : _).1) h3).trans h4))
  simp only [LinearMap.comp_apply, LinearEquiv.refl_toLinearMap, TensorProduct.map_id,
    LinearMap.id_apply]
  change TauCeti.Comodule.corestrictCoact (M := R) (RationalGL2.gl2ToB R).hom.toCoalgHom r =
    TauCeti.Comodule.groupLikeCoact (RationalGL2.weightChar R m m) r
  rw [TauCeti.Comodule.corestrictCoact_apply, TauCeti.Comodule.groupLike_coact_apply,
    TensorProduct.map_tmul, LinearMap.id_apply]
  exact congrArg (r ⊗ₜ[R] ·) hdet |>.trans
    (TauCeti.Comodule.groupLike_coact_apply (RationalGL2.weightChar R m m) r).symm

end BMonoidal

/-- `Ad = std ⊗ std∨` is a good `ℤ`-module (`BS2` L642, L648). -/
theorem isGoodIntModule_adObj : RationalGL2.IsGoodIntModule (RationalGL2.adObj ℤ) :=
  isGoodIntModule_of_finite RationalGL2.isGoodFiniteIntModule_basic.2.2.2

/-- Every tensor power `Ad^{⊗ m}` is a good `ℤ`-module (`BS2` L648, L764). -/
theorem isGoodIntModule_adTensorPow (m : ℕ) :
    RationalGL2.IsGoodIntModule (adTensorPow ℤ m) := by
  induction m with
  | zero => exact isGoodIntModule_of_finite RationalGL2.isGoodFiniteIntModule_basic.1
  | succ m ih => exact RationalGL2.isGoodIntModule_tensorGL2 isGoodIntModule_adObj ih

/-- `Ad^{⊗ m} ⊗ R_poly` is `B`-acyclic for all `m : ℕ` (`BS2` Cor. 7.9(2), L764). -/
theorem borelCohomology_adTensorPow_rPoly_acyclic (sh : MatrixShape) (m : ℕ) {i : ℕ} (hi : 0 < i) :
    Subsingleton (RationalGL2.borelCohomology ℤ
      (RationalGL2.tensorB ℤ ((RationalGL2.resB ℤ).obj (adTensorPow ℤ m)) (RPolyBMod sh)) i) :=
  RationalGL2.borelCohomology_tensor_rPoly_acyclic (R0Ring sh)
    (isGoodIntModule_adTensorPow m) sh.r sh.B0 hi

/-- Canonical `B`-module isomorphism `𝒱 ⊗ 𝒱∨ ≅ Ad|_B` (`BS2` L739). -/
theorem scriptV_tensor_dual_iso_ad :
    Nonempty (RationalGL2.tensorB ℤ (scriptV ℤ) (scriptVDual ℤ) ≅
      (RationalGL2.resB ℤ).obj (RationalGL2.adObj ℤ)) :=
  ⟨(tensorBFourSwap ℤ _ _ _ _).trans ((tensorBMapIso ℤ (resBTensorIso ℤ _ _).symm
    ((charModuleMulIso ℤ 0 (-1) 0 1).trans ((eqToIso (by norm_num)).trans
      (charModuleZeroIso ℤ)))).trans (tensorBRid ℤ _))⟩

/-- Canonical `B`-module isomorphism `𝒱 ⊗ 𝒱 ≅ Ad|_B(1)` (`BS2` L739). -/
theorem scriptV_tensor_self_iso_ad_twist :
    Nonempty (RationalGL2.tensorB ℤ (scriptV ℤ) (scriptV ℤ) ≅
      RationalGL2.bTwist ℤ ((RationalGL2.resB ℤ).obj (RationalGL2.adObj ℤ)) 1) := by
  let e0 := (RationalGL2.resB ℤ).mapIso
    (Classical.choice (RationalGL2.stdDualObj_iso_std_tensor_detInv ℤ))
  let e1 := (e0.trans (resBTensorIso ℤ _ _)).trans (tensorBMapIso ℤ (Iso.refl _) (resBDetPowIso ℤ (-1)))
  let eDual : (RationalGL2.resB ℤ).obj (RationalGL2.stdObj ℤ) ≅
      RationalGL2.tensorB ℤ ((RationalGL2.resB ℤ).obj (RationalGL2.stdDualObj ℤ))
        (RationalGL2.charModule ℤ 1 1) :=
    ((tensorBRid ℤ _).symm.trans (tensorBMapIso ℤ (Iso.refl _)
      ((charModuleZeroIso ℤ).symm.trans ((eqToIso (by norm_num)).trans
        (charModuleMulIso ℤ (-1) (-1) 1 1).symm)))).trans
      ((tensorBAssoc ℤ _ _ _).symm.trans (tensorBMapIso ℤ e1.symm (Iso.refl _)))
  let eV : scriptV ℤ ≅ RationalGL2.tensorB ℤ
      ((RationalGL2.resB ℤ).obj (RationalGL2.stdDualObj ℤ)) (RationalGL2.charModule ℤ 1 0) :=
    (tensorBMapIso ℤ eDual (Iso.refl _)).trans ((tensorBAssoc ℤ _ _ _).trans
      (tensorBMapIso ℤ (Iso.refl _) ((charModuleMulIso ℤ 1 1 0 (-1)).trans (eqToIso (by norm_num)))))
  exact ⟨(tensorBMapIso ℤ (Iso.refl _) eV).trans ((tensorBFourSwap ℤ _ _ _ _).trans
    (tensorBMapIso ℤ (resBTensorIso ℤ _ _).symm
      ((charModuleMulIso ℤ 0 (-1) 1 0).trans (eqToIso (by norm_num)))))⟩


end Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper
