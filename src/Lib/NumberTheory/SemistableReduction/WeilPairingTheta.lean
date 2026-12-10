module

public import Lib.NumberTheory.SemistableReduction.TateModuleRM
public import Lib.NumberTheory.SemistableReduction.UnipotentInertia
public import Lib.NumberTheory.SemistableReduction.WeilPairingThetaBasic
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma

/-!
# `ℓ`-adic Weil Pairing on the RM Tate Module via Algebraic Theta Commutators

Assembles `thetaCommutator` on the geometric generic fibre of an RM family along a generic arc `γ`
into `rmTateWeilPairing`, proves alternation, `𝓞 F`-balance, cyclotomic Galois equivariance, and
nondegeneracy, and extends it to a rational `ℚ_[ℓ]`-bilinear pairing `exists_rmRatWeilPairing`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory NumberField Over
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Geometry.Engine New New.LineBundle New.ThetaTori New.Variety
open TauCeti (TateModule TateModuleLevel PadicTateTwist tateModuleTransition tateModuleTransition_apply)
open TauCeti.TateModule (proj proj_succ proj_smul)
open TauCeti.HilbertModular
open scoped nonZeroDivisors NumberField TensorProduct TauCeti.AlgebraicGeometry.AbelianVariety.Hom

attribute [local instance] CategoryTheory.Hom.monoid CategoryTheory.Hom.group CategoryTheory.Hom.commGroup

namespace Lib.NumberTheory.SemistableReduction

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ} [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
  {X : RMConcreteFamily P he hn hr hr1 i ιO C} {z₀ : C.scheme.left} (γ : RMGenericArc X z₀)

local notation "Ē" => AlgebraicClosure (RMGenericArc.E γ)
local notation "TĒ" => Over.mk (Spec.algebraMap (RMGenericArc.E γ) (AlgebraicClosure (RMGenericArc.E γ)))
local notation "Gal" => Field.absoluteGaloisGroup (RMGenericArc.E γ)
local notation "𝔏" => polarizationLattice (P : FractionalIdeal (𝓞 F)⁰ F)

/-! ### 1. Geometric generic fibre, line bundle, and base-change comparisons -/

/-- The generic fibre of `X.A_U` over `Spec γ.E`. -/
abbrev rmFiberE : Over (Spec (.of γ.E)) := (Over.pullback γ.genPoint).obj X.A_U
/-- The geometric generic fibre of `X.A_U` over `Spec (AlgebraicClosure γ.E)`. -/
abbrev rmFiberBar : Over (Spec (.of Ē)) := (Over.pullback (specMap (algebraMap γ.E Ē))).obj (rmFiberE γ)
/-- The polarization line bundle pulled back to `rmFiberE γ`. -/
abbrev rmLineBundleE : LineBundle (rmFiberE γ).left (RMLevelIndex P e (r * r * n)) :=
  X.N_U.pull ((Over.mapPullbackAdj γ.genPoint).counit.app X.A_U).left
/-- The polarization line bundle pulled back to `rmFiberBar γ`. -/
abbrev rmLineBundleBar : LineBundle (rmFiberBar γ).left (RMLevelIndex P e (r * r * n)) :=
  (rmLineBundleE γ).pull ((Over.mapPullbackAdj (specMap (algebraMap γ.E Ē))).counit.app (rmFiberE γ)).left

lemma rmLineBundleE_isLinearSystem : (rmLineBundleE γ).IsLinearSystem := X.embeds.isLinearSystem.pull _
lemma rmLineBundleE_parallelogram : (rmLineBundleE γ).picClass.ParallelogramLaw := parallelogramLaw_pull_of_isGroupBaseChange (isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) γ.genPoint) X.parallelogram
lemma rmLineBundleBar_isLinearSystem : (rmLineBundleBar γ).IsLinearSystem := (rmLineBundleE_isLinearSystem γ).pull _
lemma rmLineBundleBar_parallelogram : (rmLineBundleBar γ).picClass.ParallelogramLaw := parallelogramLaw_pull_of_isGroupBaseChange (isGroupBaseChange_counit (O := 𝓞 F) (A := rmFiberE γ) (specMap (algebraMap γ.E Ē))) (rmLineBundleE_parallelogram γ)
lemma rmFiberBar_hasConstFunctions : HasConstFunctions (rmFiberBar γ).hom := by
  have : AlgebraicGeometry.IsIntegral (rmFiberBar γ).left := inferInstance; have : IsProper (rmFiberBar γ).hom := (inferInstance : IsAbelianScheme (rmFiberBar γ)).toIsProper
  exact hasConstFunctions_of_isPullback (Over.w (AddMonObj.zero (X := rmFiberBar γ))) .of_id_fst

/-- Identification of `rmAbVarPoints γ` with the `Ē`-sections of `rmFiberBar γ`. -/
def rmPtsBarEquiv : rmAbVarPoints γ ≃ₗ[𝓞 F] (𝟙_ (Over (Spec (.of Ē))) ⟶ rmFiberBar γ) :=
  let eT : (Over.map γ.genPoint).obj ((Over.map (specMap (algebraMap γ.E Ē))).obj (𝟙_ (Over (Spec (.of Ē))))) ≅ (Over.map γ.genPoint).obj TĒ :=
    Over.isoMk (Iso.refl _) (by change 𝟙 _ ≫ Spec.algebraMap γ.E Ē ≫ γ.genPoint = (𝟙 _ ≫ specMap (algebraMap γ.E Ē)) ≫ γ.genPoint; simp [specMap, Spec.algebraMap])
  let precomp : ((Over.map γ.genPoint).obj TĒ ⟶ X.A_U) ≃ₗ[𝓞 F] ((Over.map γ.genPoint).obj ((Over.map (specMap (algebraMap γ.E Ē))).obj (𝟙_ (Over (Spec (.of Ē))))) ⟶ X.A_U) :=
    { toFun := fun u ↦ eT.hom ≫ u, invFun := fun u ↦ eT.inv ≫ u
      left_inv := fun u ↦ by dsimp only; rw [← Category.assoc, eT.inv_hom_id, Category.id_comp], right_inv := fun u ↦ by dsimp only; rw [← Category.assoc, eT.hom_inv_id, Category.id_comp]
      map_add' := fun u v ↦ comp_add eT.hom u v, map_smul' := fun d u ↦ ModuleObj.comp_smul eT.hom d u }
  ((rmPtsLinearEquiv γ).trans precomp).trans <| (isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) γ.genPoint).pointEquiv.symm.trans
    (isGroupBaseChange_counit (O := 𝓞 F) (A := rmFiberE γ) (specMap (algebraMap γ.E Ē))).pointEquiv.symm

private lemma rmPtsBarEquiv_comp_left (x : rmAbVarPoints γ) :
    (rmPtsBarEquiv γ x).left ≫ ((Over.mapPullbackAdj (specMap (algebraMap γ.E Ē))).counit.app (rmFiberE γ)).left ≫
      ((Over.mapPullbackAdj γ.genPoint).counit.app X.A_U).left = (rmPtsLinearEquiv γ x).left := by
  let hE := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) γ.genPoint; let hĒ := isGroupBaseChange_counit (O := 𝓞 F) (A := rmFiberE γ) (specMap (algebraMap γ.E Ē))
  have h1 : (hE.pointEquiv (hĒ.pointEquiv (rmPtsBarEquiv γ x))).left = 𝟙 _ ≫ (rmPtsLinearEquiv γ x).left := by
    change (hE.pointEquiv (hĒ.pointEquiv (hĒ.pointEquiv.symm (hE.pointEquiv.symm _)))).left = _; rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]; rfl
  simpa [IsGroupBaseChange.pointEquiv_apply, Category.assoc] using h1

private lemma rmPtsBarEquiv_galois (g : Gal) (x : rmAbVarPoints γ) :
    rmPtsBarEquiv γ (rmPointsGaloisAction γ g x) = galoisPointAct
      (isGroupBaseChange_counit (O := 𝓞 F) (A := rmFiberE γ) (specMap (algebraMap γ.E Ē))) g (rmPtsBarEquiv γ x) := by
  let hE := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) γ.genPoint; let hĒ := isGroupBaseChange_counit (O := 𝓞 F) (A := rmFiberE γ) (specMap (algebraMap γ.E Ē))
  refine galoisPointAct_eq_of_comp hĒ g (hE.isPullback.hom_ext ?_ ?_)
  · rw [Category.assoc, rmPtsBarEquiv_comp_left, rmPtsLinearEquiv_galois, Category.assoc, Category.assoc, rmPtsBarEquiv_comp_left]; rfl
  · have hg : specMap g.toRingHom ≫ specMap (algebraMap γ.E Ē) = specMap (algebraMap γ.E Ē) := by
      rw [specMap, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]; exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) g.toAlgHom.comp_algebraMap
    have hw (y : 𝟙_ (Over (Spec (.of Ē))) ⟶ rmFiberBar γ) : y.left ≫ ((Over.mapPullbackAdj (specMap (algebraMap γ.E Ē))).counit.app (rmFiberE γ)).left ≫ (rmFiberE γ).hom = specMap (algebraMap γ.E Ē) := by
      rw [hĒ.isPullback.w, ← Category.assoc, Over.w y]; exact Category.id_comp _
    rw [Category.assoc, hw, Category.assoc, Category.assoc, hw, hg]

private lemma rmEmbBar_thetaCommutator {m : ℕ} {x y : rmAbVarPoints γ} (hx : m • x = 0) (hy : m • y = 0) {a b : RMComplexSpace F}
    (ha : rmComplexCmp γ x = (X.u X.τ₀).expMap a) (hb : rmComplexCmp γ y = (X.u X.τ₀).expMap b) :
    rmEmbBar γ (thetaCommutator (rmLineBundleBar γ) (rmLineBundleBar_isLinearSystem γ) (rmLineBundleBar_parallelogram γ)
      (rmFiberBar_hasConstFunctions γ) m (rmPtsBarEquiv γ x) (rmPtsBarEquiv γ y)
      (by rw [← map_nsmul, hx, map_zero]) (by rw [← map_nsmul, hy, map_zero])) = (m • rmAutomorphyForm e (r * r * n) X.τ₀).riemannPhase a b := by
  let A_ℂ := (Over.pullback (X.ηU X.τ₀)).obj X.A_U; let hE := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) γ.genPoint
  let hĒ := isGroupBaseChange_counit (O := 𝓞 F) (A := rmFiberE γ) (specMap (algebraMap γ.E Ē))
  let hℂ := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU X.τ₀); let pE := (Over.mapPullbackAdj γ.genPoint).counit.app X.A_U
  let pĒ := (Over.mapPullbackAdj (specMap (algebraMap γ.E Ē))).counit.app (rmFiberE γ); let pℂ := (Over.mapPullbackAdj (X.ηU X.τ₀)).counit.app X.A_U
  have hι_comp : specMap (rmEmbBar γ) ≫ specMap (algebraMap γ.E Ē) = specMap γ.ι := by
    rw [specMap, specMap, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, rmEmbBar_comp]
  have hη_comp : specMap γ.ι ≫ γ.genPoint = X.ηU X.τ₀ := specMap_ι_comp_genPoint γ
  let qE : A_ℂ.left ⟶ (rmFiberE γ).left := hE.isPullback.lift pℂ.left (A_ℂ.hom ≫ specMap γ.ι) (by rw [hℂ.isPullback.w, Category.assoc, hη_comp])
  have hqE_pb : IsPullback qE A_ℂ.hom (rmFiberE γ).hom (specMap γ.ι) :=
    IsPullback.of_right (by simpa only [qE, hE.isPullback.lift_fst, hη_comp] using hℂ.isPullback) (by simp [qE]) hE.isPullback
  let qĒ : A_ℂ.left ⟶ (rmFiberBar γ).left := hĒ.isPullback.lift qE (A_ℂ.hom ≫ specMap (rmEmbBar γ)) (by rw [hE.isPullback.lift_snd, Category.assoc, hι_comp])
  let p_cmp : (Over.map (specMap (rmEmbBar γ))).obj A_ℂ ⟶ rmFiberBar γ := Over.homMk qĒ (hĒ.isPullback.lift_snd _ _ _)
  have hp_comp : p_cmp.left ≫ pĒ.left ≫ pE.left = pℂ.left := by
    change qĒ ≫ pĒ.left ≫ pE.left = pℂ.left; rw [← Category.assoc, hĒ.isPullback.lift_fst, hE.isPullback.lift_fst]
  have hbc_cmp : IsGroupBaseChange (R := 𝓞 F) (specMap (rmEmbBar γ)) p_cmp :=
    { isPullback := IsPullback.of_right (by simpa only [p_cmp, Over.homMk_left, qĒ, hĒ.isPullback.lift_fst, hι_comp] using hqE_pb) (Over.w p_cmp) hĒ.isPullback
      linear := fun {U} ↦ by
        let eU : (Over.map γ.genPoint).obj ((Over.map (specMap (algebraMap γ.E Ē))).obj ((Over.map (specMap (rmEmbBar γ))).obj U)) ⟶ (Over.map (X.ηU X.τ₀)).obj U :=
          Over.homMk (𝟙 U.left) (by change 𝟙 U.left ≫ U.hom ≫ X.ηU X.τ₀ = ((U.hom ≫ specMap (rmEmbBar γ)) ≫ specMap (algebraMap γ.E Ē)) ≫ γ.genPoint; simp only [Category.id_comp, ← hη_comp, ← hι_comp, Category.assoc])
        have hpt (u : U ⟶ A_ℂ) : hE.pointEquiv (hĒ.pointEquiv ((Over.map (specMap (rmEmbBar γ))).map u ≫ p_cmp)) = eU ≫ hℂ.pointEquiv u :=
          OverMorphism.ext (by simp only [IsGroupBaseChange.pointEquiv_apply, Over.comp_left, Over.map_map_left, Category.assoc, eU, Over.homMk_left]; exact (congrArg (u.left ≫ ·) hp_comp).trans (Category.id_comp _).symm)
        exact ⟨fun u v ↦ hĒ.pointEquiv.injective (hE.pointEquiv.injective (by rw [map_add, map_add, hpt, hpt, hpt, map_add, comp_add])),
          fun d u ↦ hĒ.pointEquiv.injective (hE.pointEquiv.injective (by rw [map_smul, map_smul, hpt, hpt, map_smul, ModuleObj.comp_smul]))⟩ }
  have hθ : HasThetaCoords (X.u X.τ₀).lattice (atGeneric (X.u X.τ₀).expMap) ((rmLineBundleBar γ).pull (Y := A_ℂ.left) p_cmp.left)
      (rmAutomorphyForm e (r * r * n) X.τ₀) (rmMultiplier e (r * r * n) X.τ₀) (flip (rmLevelThetaCoord P e n r X.τ₀)) := by
    rw [rmLineBundleBar, rmLineBundleE, ← LineBundle.pull_comp, ← LineBundle.pull_comp, Category.assoc, hp_comp]; exact X.u_theta X.τ₀
  have hlift (z : rmAbVarPoints γ) (v : RMComplexSpace F) (hz : rmComplexCmp γ z = (X.u X.τ₀).expMap v) :
      ((X.u X.τ₀).expMap v).left ≫ p_cmp.left = specMap (rmEmbBar γ) ≫ (rmPtsBarEquiv γ z).left := by
    rw [← hz]; refine hĒ.isPullback.hom_ext (hE.isPullback.hom_ext ?_ ?_) ?_
    · rw [Category.assoc, Category.assoc, hp_comp, Category.assoc, Category.assoc, rmPtsBarEquiv_comp_left]
      have hcmp := congrArg CommaMorphism.left (pointEquiv_rmComplexCmp γ z)
      simp only [IsGroupBaseChange.pointEquiv_apply, Over.comp_left, Over.map_map_left, rmCmpHom, Over.homMk_left] at hcmp; exact hcmp
    · have hw1 : ((rmComplexCmp γ z).left ≫ p_cmp.left) ≫ (rmFiberBar γ).hom = specMap (rmEmbBar γ) := by
        rw [Category.assoc, Over.w p_cmp, Over.map_obj_hom, ← Category.assoc, Over.w (rmComplexCmp γ z)]; exact Category.id_comp _
      have hw2 : (specMap (rmEmbBar γ) ≫ (rmPtsBarEquiv γ z).left) ≫ (rmFiberBar γ).hom = specMap (rmEmbBar γ) := by
        rw [Category.assoc, Over.w (rmPtsBarEquiv γ z)]; exact Category.comp_id _
      rw [Category.assoc, hĒ.isPullback.w, ← Category.assoc, hw1, Category.assoc, hĒ.isPullback.w, ← Category.assoc, hw2]
    · rw [Category.assoc, Over.w p_cmp, Over.map_obj_hom, ← Category.assoc, Over.w (rmComplexCmp γ z), Category.assoc, Over.w (rmPtsBarEquiv γ z)]
      exact (Category.id_comp _).trans (Category.comp_id _).symm
  exact map_thetaCommutator_eq_riemannPhase (rmEmbBar γ) hbc_cmp (X.u X.τ₀) (rmLineBundleBar γ)
    (rmLineBundleBar_isLinearSystem γ) (rmLineBundleBar_parallelogram γ) (rmFiberBar_hasConstFunctions γ) hθ m _ _ (hlift x a ha) (hlift y b hb)

/-! ### 2. The `ℓ`-adic Weil pairing `rmTateWeilPairing` -/

section TateWeilPairing
variable (ℓ : ℕ)

/-- Finite-level theta-commutator pairing `A[ℓ^k] × A[ℓ^k] → μ_{ℓ^k}(Ē)`. -/
def rmWeilLevel (k : ℕ) : TateModuleLevel ℓ (rmAbVarPoints γ) k →+ TateModuleLevel ℓ (rmAbVarPoints γ) k →+ TateModuleLevel ℓ (Additive Ēˣ) k :=
  let c (x y : TateModuleLevel ℓ (rmAbVarPoints γ) k) : Ē := thetaCommutator (rmLineBundleBar γ) (rmLineBundleBar_isLinearSystem γ) (rmLineBundleBar_parallelogram γ) (rmFiberBar_hasConstFunctions γ) (ℓ ^ k)
    (rmPtsBarEquiv γ x.1) (rmPtsBarEquiv γ y.1) (by rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp x.2, map_zero]) (by rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp y.2, map_zero])
  let pair (x y : TateModuleLevel ℓ (rmAbVarPoints γ) k) : TateModuleLevel ℓ (Additive Ēˣ) k := (PadicTateTwist.levelAddEquivRootsOfUnity k).symm <| Additive.ofMul
    ⟨Units.mk0 (c x y) (thetaCommutator_ne_zero _ _ _ _ _ _ _ _ _), (_root_.mem_rootsOfUnity (ℓ ^ k) _).mpr <| Units.ext <| by simpa using thetaCommutator_pow_eq_one _ _ _ _ _ _ _ _ _⟩
  AddMonoidHom.mk' (fun x ↦ AddMonoidHom.mk' (pair x) fun y₁ y₂ ↦ (PadicTateTwist.levelAddEquivRootsOfUnity k).injective <| Additive.toMul.injective <| Subtype.ext <| Units.ext <| by
      simp only [pair, AddEquiv.apply_symm_apply, map_add, toMul_ofMul, toMul_add, Subgroup.coe_mul, Units.val_mul, Units.val_mk0, c, AddSubgroup.coe_add]
      simpa only [map_add] using thetaCommutator_add_right (rmLineBundleBar γ) (rmLineBundleBar_isLinearSystem γ) (rmLineBundleBar_parallelogram γ) (rmFiberBar_hasConstFunctions γ) (ℓ ^ k)
        (hx := by rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp x.2, map_zero]) (hy₁ := by rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp y₁.2, map_zero]) (hy₂ := by rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp y₂.2, map_zero]))
    fun x₁ x₂ ↦ AddMonoidHom.ext fun y ↦ (PadicTateTwist.levelAddEquivRootsOfUnity k).injective <| Additive.toMul.injective <| Subtype.ext <| Units.ext <| by
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, pair, AddEquiv.apply_symm_apply, map_add, toMul_ofMul, toMul_add, Subgroup.coe_mul, Units.val_mul, Units.val_mk0, c, AddSubgroup.coe_add]
      simpa only [map_add] using thetaCommutator_add_left (rmLineBundleBar γ) (rmLineBundleBar_isLinearSystem γ) (rmLineBundleBar_parallelogram γ) (rmFiberBar_hasConstFunctions γ) (ℓ ^ k)
        (hx₁ := by rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp x₁.2, map_zero]) (hx₂ := by rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp x₂.2, map_zero]) (hy := by rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp y.2, map_zero])

lemma coe_rmWeilLevel (k : ℕ) (x y : TateModuleLevel ℓ (rmAbVarPoints γ) k) : (((rmWeilLevel γ ℓ k x y : Additive Ēˣ).toMul : Ēˣ) : Ē) =
    thetaCommutator (rmLineBundleBar γ) (rmLineBundleBar_isLinearSystem γ) (rmLineBundleBar_parallelogram γ) (rmFiberBar_hasConstFunctions γ) (ℓ ^ k) (rmPtsBarEquiv γ x.1) (rmPtsBarEquiv γ y.1)
      (by rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp x.2, map_zero]) (by rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp y.2, map_zero]) := by
  simp only [rmWeilLevel, AddMonoidHom.mk'_apply, PadicTateTwist.coe_levelAddEquivRootsOfUnity_symm, toMul_ofMul, Units.val_mk0]

lemma rmWeilLevel_transition (x y : rmTateModule γ ℓ) (k : ℕ) : tateModuleTransition ℓ (Additive Ēˣ) k (rmWeilLevel γ ℓ (k + 1) (proj (k + 1) x) (proj (k + 1) y)) = rmWeilLevel γ ℓ k (proj k x) (proj k y) := by
  apply Subtype.ext; apply Additive.toMul.injective; apply Units.ext; apply (rmEmbBar γ).injective
  simp only [tateModuleTransition_apply, toMul_nsmul, Units.val_pow_eq_pow_val, map_pow, coe_rmWeilLevel]
  obtain ⟨a, ha⟩ := (X.u X.τ₀).surjective (rmComplexCmp γ (proj (k + 1) x).1); obtain ⟨b, hb⟩ := (X.u X.τ₀).surjective (rmComplexCmp γ (proj (k + 1) y).1)
  have ha' : rmComplexCmp γ (proj k x).1 = (X.u X.τ₀).expMap (ℓ • a) := by rw [← congrArg Subtype.val (proj_succ x k), tateModuleTransition_apply, map_nsmul, ha.symm, map_nsmul]
  have hb' : rmComplexCmp γ (proj k y).1 = (X.u X.τ₀).expMap (ℓ • b) := by rw [← congrArg Subtype.val (proj_succ y k), tateModuleTransition_apply, map_nsmul, hb.symm, map_nsmul]
  rw [rmEmbBar_thetaCommutator γ (AddSubgroup.torsionBy.nsmul_iff.mp (proj (k + 1) x).2) (AddSubgroup.torsionBy.nsmul_iff.mp (proj (k + 1) y).2) ha.symm hb.symm,
    rmEmbBar_thetaCommutator γ (AddSubgroup.torsionBy.nsmul_iff.mp (proj k x).2) (AddSubgroup.torsionBy.nsmul_iff.mp (proj k y).2) ha' hb']
  simp only [RealComplexForm.riemannPhase, coe_fourierChar_eq_exp, ← Complex.exp_natCast_mul]
  congr 1; simp only [map_nsmul, LinearMap.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_pow, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast]; ring

/-- Bi-additive assembly of `rmWeilLevel` into `PadicTateTwist ℓ Ē`. -/
def rmWeilAdd : rmTateModule γ ℓ →+ rmTateModule γ ℓ →+ PadicTateTwist ℓ Ē :=
  AddMonoidHom.mk' (fun x ↦ TateModule.lift (fun k ↦ (rmWeilLevel γ ℓ k (proj k x)).comp (proj k)) (fun k ↦ AddMonoidHom.ext fun y ↦ rmWeilLevel_transition γ ℓ x y k))
    fun x y ↦ AddMonoidHom.ext fun z ↦ TateModule.ext fun k ↦ by simp only [AddMonoidHom.add_apply, map_add, ← AddMonoidHom.comp_apply, TateModule.proj_lift]; simp
private lemma proj_rmWeilAdd (x y : rmTateModule γ ℓ) (k : ℕ) : proj k (rmWeilAdd γ ℓ x y) = rmWeilLevel γ ℓ k (proj k x) (proj k y) := DFunLike.congr_fun (TateModule.proj_lift _ _ k) y

variable [Fact ℓ.Prime]

/-- **The `ℓ`-adic Weil pairing** on `rmTateModule γ ℓ`, taking values in `PadicTateTwist ℓ Ē`. -/
def rmTateWeilPairing : rmTateModule γ ℓ →ₗ[ℤ_[ℓ]] rmTateModule γ ℓ →ₗ[ℤ_[ℓ]] PadicTateTwist ℓ Ē where
  toFun x :=
    { toFun := fun y ↦ rmWeilAdd γ ℓ x y, map_add' := fun y z ↦ map_add (rmWeilAdd γ ℓ x) y z
      map_smul' := fun a y ↦ TateModule.ext fun k ↦ by
        simp only [proj_rmWeilAdd, proj_smul, RingHom.id_apply]; exact ZMod.map_smul (rmWeilLevel γ ℓ k (proj k x)) (PadicInt.toZModPow k a) (proj k y) }
  map_add' x y := LinearMap.ext fun z ↦ DFunLike.congr_fun (map_add (rmWeilAdd γ ℓ) x y) z
  map_smul' a x := LinearMap.ext fun y ↦ TateModule.ext fun k ↦ by
    simp only [LinearMap.smul_apply, RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, proj_rmWeilAdd, proj_smul]; exact ZMod.map_smul ((rmWeilLevel γ ℓ k).flip (proj k y)) (PadicInt.toZModPow k a) (proj k x)

private lemma coe_proj_rmTateWeilPairing (x y : rmTateModule γ ℓ) (k : ℕ) : (((PadicTateTwist.proj k (rmTateWeilPairing γ ℓ x y)).toMul : Ēˣ) : Ē) =
    thetaCommutator (rmLineBundleBar γ) (rmLineBundleBar_isLinearSystem γ) (rmLineBundleBar_parallelogram γ) (rmFiberBar_hasConstFunctions γ) (ℓ ^ k)
      (rmPtsBarEquiv γ (proj k x).1) (rmPtsBarEquiv γ (proj k y).1) (by rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp (proj k x).2, map_zero])
      (by rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp (proj k y).2, map_zero]) := by
  rw [PadicTateTwist.coe_proj, show proj k (rmTateWeilPairing γ ℓ x y) = rmWeilLevel γ ℓ k (proj k x) (proj k y) from proj_rmWeilAdd γ ℓ x y k]; exact coe_rmWeilLevel γ ℓ k (proj k x) (proj k y)

/-- `rmTateWeilPairing` is alternating. -/
theorem rmTateWeilPairing_self (x : rmTateModule γ ℓ) : rmTateWeilPairing γ ℓ x x = 0 := by
  refine PadicTateTwist.ext fun k ↦ Additive.toMul.injective <| Subtype.ext <| Units.ext ?_
  rw [map_zero, toMul_zero, OneMemClass.coe_one, Units.val_one, coe_proj_rmTateWeilPairing]; exact thetaCommutator_self _ _ _ _ _ _ _

/-- `rmTateWeilPairing` is balanced for the real multiplication action of `𝓞 F`. -/
theorem rmTateWeilPairing_smul_left (d : 𝓞 F) (x y : rmTateModule γ ℓ) :
    rmTateWeilPairing γ ℓ (d • x) y = rmTateWeilPairing γ ℓ x (d • y) := by
  have hℓ0 : ℓ ≠ 0 := (Fact.out : ℓ.Prime).ne_zero
  refine PadicTateTwist.ext fun k ↦ Additive.toMul.injective <| Subtype.ext <| Units.ext <| (rmEmbBar γ).injective ?_
  rw [coe_proj_rmTateWeilPairing, coe_proj_rmTateWeilPairing]
  obtain ⟨u, -, hu⟩ := exists_rmExpF_eq γ (pow_ne_zero k hℓ0) (proj k x).1 (AddSubgroup.torsionBy.nsmul_iff.mp (proj k x).2)
  obtain ⟨w, -, hw⟩ := exists_rmExpF_eq γ (pow_ne_zero k hℓ0) (proj k y).1 (AddSubgroup.torsionBy.nsmul_iff.mp (proj k y).2)
  have hu' : rmComplexCmp γ (proj k x).1 = (X.u X.τ₀).expMap (rmPeriodMap X.τ₀ (((ℓ ^ k : ℕ) : F)⁻¹ • u)) := hu
  have hw' : rmComplexCmp γ (proj k y).1 = (X.u X.τ₀).expMap (rmPeriodMap X.τ₀ (((ℓ ^ k : ℕ) : F)⁻¹ • w)) := hw
  have hdx : rmComplexCmp γ (proj k (d • x)).1 = (X.u X.τ₀).expMap (rmPeriodMap X.τ₀ (fun j ↦ (d : F) * (((ℓ ^ k : ℕ) : F)⁻¹ • u) j)) := by rw [coe_proj_smul_rmTateModule, map_smul, hu, ← rmExpF_smul]; rfl
  have hdy : rmComplexCmp γ (proj k (d • y)).1 = (X.u X.τ₀).expMap (rmPeriodMap X.τ₀ (fun j ↦ (d : F) * (((ℓ ^ k : ℕ) : F)⁻¹ • w) j)) := by rw [coe_proj_smul_rmTateModule, map_smul, hw, ← rmExpF_smul]; rfl
  rw [rmEmbBar_thetaCommutator γ (AddSubgroup.torsionBy.nsmul_iff.mp (proj k (d • x)).2) (AddSubgroup.torsionBy.nsmul_iff.mp (proj k y).2) hdx hw',
    rmEmbBar_thetaCommutator γ (AddSubgroup.torsionBy.nsmul_iff.mp (proj k x).2) (AddSubgroup.torsionBy.nsmul_iff.mp (proj k (d • y)).2) hu' hdy]
  simp only [RealComplexForm.riemannPhase, map_nsmul, LinearMap.smul_apply, rmAutomorphyForm_riemannForm_periodMap]
  rw [show e * ((d : F) * (((ℓ ^ k : ℕ) : F)⁻¹ • u) 1 * (((ℓ ^ k : ℕ) : F)⁻¹ • w) 0 - (d : F) * (((ℓ ^ k : ℕ) : F)⁻¹ • u) 0 * (((ℓ ^ k : ℕ) : F)⁻¹ • w) 1) =
    e * ((((ℓ ^ k : ℕ) : F)⁻¹ • u) 1 * ((d : F) * (((ℓ ^ k : ℕ) : F)⁻¹ • w) 0) - (((ℓ ^ k : ℕ) : F)⁻¹ • u) 0 * ((d : F) * (((ℓ ^ k : ℕ) : F)⁻¹ • w) 1)) by ring]

/-- `rmTateWeilPairing` is Galois-equivariant with multiplier the `ℓ`-adic cyclotomic character. -/
theorem rmTateWeilPairing_galois (g : Gal) (x y : rmTateModule γ ℓ) :
    rmTateWeilPairing γ ℓ (rmGaloisRep γ ℓ g x) (rmGaloisRep γ ℓ g y) =
      ((cyclotomicCharacter Ē ℓ g.toRingEquiv : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • rmTateWeilPairing γ ℓ x y := by
  let σ : Ē ≃ₐ[γ.E] Ē := g; change rmTateWeilPairing γ ℓ (rmGaloisRep γ ℓ σ x) (rmGaloisRep γ ℓ σ y) = ((cyclotomicCharacter Ē ℓ σ.toRingEquiv : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • rmTateWeilPairing γ ℓ x y
  rw [← PadicTateTwist.galoisRepresentation_apply_eq_smul (F := γ.E) σ]
  refine PadicTateTwist.ext fun k ↦ Additive.toMul.injective <| Subtype.ext <| Units.ext ?_
  rw [coe_proj_rmTateWeilPairing, PadicTateTwist.coe_proj, PadicTateTwist.coe_tateModuleProj_galoisRepresentation, ← PadicTateTwist.coe_proj, coe_proj_rmTateWeilPairing]
  have hgx : rmPtsBarEquiv γ (proj k (rmGaloisRep γ ℓ σ x)).1 = galoisPointAct
      (isGroupBaseChange_counit (O := 𝓞 F) (A := rmFiberE γ) (specMap (algebraMap γ.E Ē))) σ (rmPtsBarEquiv γ (proj k x).1) := by rw [coe_proj_rmGaloisRep, rmPtsBarEquiv_galois]
  have hgy : rmPtsBarEquiv γ (proj k (rmGaloisRep γ ℓ σ y)).1 = galoisPointAct
      (isGroupBaseChange_counit (O := 𝓞 F) (A := rmFiberE γ) (specMap (algebraMap γ.E Ē))) σ (rmPtsBarEquiv γ (proj k y).1) := by rw [coe_proj_rmGaloisRep, rmPtsBarEquiv_galois]
  rw [map_thetaCommutator_galois (isGroupBaseChange_counit (O := 𝓞 F) (A := rmFiberE γ) (specMap (algebraMap γ.E Ē)))
    (rmLineBundleE γ) (rmLineBundleE_isLinearSystem γ) (rmLineBundleE_parallelogram γ) (rmFiberBar_hasConstFunctions γ) (ℓ ^ k) σ
    (x := rmPtsBarEquiv γ (proj k x).1) (y := rmPtsBarEquiv γ (proj k y).1)
    (by rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp (proj k x).2, map_zero]) (by rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp (proj k y).2, map_zero])]
  simp only [hgx, hgy]

/-- `rmTateWeilPairing` is nondegenerate for every prime `ℓ`. -/
theorem rmTateWeilPairing_nondegenerate (hMulE : MulByDegree γ.E γ.abelianVariety)
    (x : rmTateModule γ ℓ) (hx : ∀ y, rmTateWeilPairing γ ℓ x y = 0) : x = 0 := by
  have hℓ0 : ℓ ≠ 0 := (Fact.out : ℓ.Prime).ne_zero; have he0 : e ≠ 0 := ne_zero_of_isTotallyPositive he.2.1
  have hdeg0 : polDegree P e ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr (polIndexIdeal_ne_bot_of_mem_ne_zero P he.1 he0)
  let M₀ : ℕ := (r * r * n) * polDegree P e; have hM₀ : M₀ ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne') hdeg0
  have hdeg_mem : (polDegree P e : F) * e⁻¹ ∈ (P : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
    obtain ⟨q, hq, hqe⟩ := FractionalIdeal.mem_singleton_mul.mp (Ideal.absNorm_mem (polIndexIdeal P e) : (polDegree P e : F) ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ e * (P⁻¹ : FractionalIdeal (𝓞 F)⁰ F))
    have hqe' : (polDegree P e : F) = e * q := by simpa [polDegree] using hqe
    rwa [show (polDegree P e : F) * e⁻¹ = q by rw [hqe']; field_simp [he0]]
  have hM₀x : (M₀ : ℤ_[ℓ]) • x = 0 := by
    rw [Nat.cast_smul_eq_nsmul]; refine TateModule.ext fun k ↦ Subtype.ext ?_; rw [map_nsmul, map_zero, AddSubgroup.coe_nsmul, ZeroMemClass.coe_zero]
    have hℓk0 : ℓ ^ k ≠ 0 := pow_ne_zero k hℓ0; have hℓkF : ((ℓ ^ k : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr hℓk0
    obtain ⟨u, -, hu⟩ := exists_rmExpF_eq γ hℓk0 (proj k x).1 (AddSubgroup.torsionBy.nsmul_iff.mp (proj k x).2)
    let c : F := ((ℓ ^ k : ℕ) : F)⁻¹ * ((r * r * n : ℕ) : F) * e
    have hdual : c • u ∈ (TauCeti.traceWedgeForm ℚ (1 : F)).dualSubmodule (Submodule.restrictScalars ℤ 𝔏) := by
      rw [LinearMap.BilinForm.mem_dualSubmodule]; intro w hw
      have hwy0 : ℓ ^ k • rmExpF X (((ℓ ^ k : ℕ) : F)⁻¹ • w) = 0 := by rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul F, smul_smul, mul_inv_cancel₀ hℓkF, one_smul]; exact rmExpF_eq_zero X hw
      obtain ⟨y₀, hy₀⟩ := exists_rmComplexCmp_eq γ hMulE hℓk0 _ hwy0
      obtain ⟨y, hy⟩ := TateModule.proj_surjective (TateModule.tateModuleTransition_surjective_of_natCard hℓ0 (natCard_rmTateModuleLevel γ ℓ hMulE)) k
        ⟨y₀, AddSubgroup.torsionBy.nsmul_iff.mpr (rmComplexCmp_injective γ (by rw [map_nsmul, hy₀, hwy0, map_zero]))⟩
      have h1 : (ℓ ^ k • rmAutomorphyForm e (r * r * n) X.τ₀).riemannPhase (rmPeriodMap X.τ₀ (((ℓ ^ k : ℕ) : F)⁻¹ • u)) (rmPeriodMap X.τ₀ (((ℓ ^ k : ℕ) : F)⁻¹ • w)) = 1 := by
        have hpx := congrArg (fun z : PadicTateTwist ℓ Ē ↦ rmEmbBar γ (((PadicTateTwist.proj k z).toMul : Ēˣ) : Ē)) (hx y)
        rw [map_zero, toMul_zero, OneMemClass.coe_one, Units.val_one, map_one, coe_proj_rmTateWeilPairing,
          rmEmbBar_thetaCommutator γ (AddSubgroup.torsionBy.nsmul_iff.mp (proj k x).2) (AddSubgroup.torsionBy.nsmul_iff.mp (proj k y).2) hu (by rw [hy]; exact hy₀)] at hpx; exact hpx
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp (by rwa [RealComplexForm.riemannPhase, coe_fourierChar_eq_exp] at h1)
      have hrf : ((ℓ ^ k • rmAutomorphyForm e (r * r * n) X.τ₀).riemannForm (rmPeriodMap X.τ₀ (((ℓ ^ k : ℕ) : F)⁻¹ • u)) (rmPeriodMap X.τ₀ (((ℓ ^ k : ℕ) : F)⁻¹ • w)) : ℂ) = (m : ℂ) :=
        mul_left_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero] : (2 * Real.pi * Complex.I : ℂ) ≠ 0) (by linear_combination hm)
      have hq : -TauCeti.traceWedgeForm ℚ (1 : F) (c • u) w = (m : ℚ) := by
        have hlin : (ℓ ^ k : ℚ) * ((r * r * n : ℚ) * Algebra.trace ℚ F (e * ((((ℓ ^ k : ℕ) : F)⁻¹ * u 1) * (((ℓ ^ k : ℕ) : F)⁻¹ * w 0) - (((ℓ ^ k : ℕ) : F)⁻¹ * u 0) * (((ℓ ^ k : ℕ) : F)⁻¹ * w 1)))) = -TauCeti.traceWedgeForm ℚ (1 : F) (c • u) w := by
          rw [TauCeti.traceWedgeForm_apply, ← map_neg, ← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul]; congr 1; simp only [c, Pi.smul_apply, smul_eq_mul, Rat.smul_def, one_mul]; push_cast; field_simp [hℓkF]; ring
        refine hlin.symm.trans (Rat.cast_injective (α := ℂ) ?_); simp only [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul, rmAutomorphyForm_riemannForm_periodMap] at hrf; simpa [Pi.smul_apply, smul_eq_mul] using hrf
      exact Submodule.mem_one.mpr ⟨-m, by simpa [map_neg] using congrArg Neg.neg hq.symm⟩
    obtain ⟨h0, h1⟩ := (mem_dualSubmodule_polarizationLattice (c := (P : FractionalIdeal (𝓞 F)⁰ F)) P.ne_zero).mp hdual
    have hM₀u : M₀ • (((ℓ ^ k : ℕ) : F)⁻¹ • u) ∈ 𝔏 := by
      rw [mem_polarizationLattice]; have hmul (j : Fin 2) : (M₀ • (((ℓ ^ k : ℕ) : F)⁻¹ • u)) j = ((polDegree P e : F) * e⁻¹) * (c • u) j := by simp only [M₀, c, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]; push_cast; field_simp [he0, hℓkF]
      exact ⟨by rw [hmul 0, ← inv_mul_cancel₀ P.ne_zero]; exact FractionalIdeal.mul_mem_mul hdeg_mem h0, by rw [hmul 1]; exact FractionalIdeal.mul_mem_mul hdeg_mem h1⟩
    exact rmComplexCmp_injective γ (by rw [map_nsmul, hu, map_zero, ← map_nsmul]; exact rmExpF_eq_zero X hM₀u)
  exact (smul_eq_zero.mp hM₀x).resolve_left (Nat.cast_ne_zero.mpr hM₀)

/-! ### 3. Rational `ℚ_[ℓ]`-bilinear Weil pairing on `rmRatTateModule γ ℓ` -/

/-- Existence of an alternating, nondegenerate, `(ℚ_[ℓ] ⊗[ℚ] F)`-balanced, cyclotomic-equivariant `ℚ_[ℓ]`-bilinear pairing on `rmRatTateModule γ ℓ`. -/
theorem exists_rmRatWeilPairing (hMulE : MulByDegree γ.E γ.abelianVariety) :
    ∃ e_rat : rmRatTateModule γ ℓ →ₗ[ℚ_[ℓ]] rmRatTateModule γ ℓ →ₗ[ℚ_[ℓ]] ℚ_[ℓ],
      (∀ x, e_rat x x = 0) ∧ (∀ x, (∀ y, e_rat x y = 0) → x = 0) ∧
      (∀ (a : ℚ_[ℓ] ⊗[ℚ] F) (x y : rmRatTateModule γ ℓ), e_rat (a • x) y = e_rat x (a • y)) ∧
      (∀ (g : Gal) (x y : rmRatTateModule γ ℓ), e_rat (padicBaseChangeRep (rmGaloisRep γ ℓ) g x) (padicBaseChangeRep (rmGaloisRep γ ℓ) g y) =
        ((cyclotomicCharacter Ē ℓ g.toRingEquiv : ℤ_[ℓ]ˣ) : ℚ_[ℓ]) • e_rat x y) := by
  have : CharZero Ē := charZero_of_injective_algebraMap (algebraMap γ.E Ē).injective
  have : ∀ k, HasEnoughRootsOfUnity Ē (ℓ ^ k) := fun k ↦ by have : NeZero ((ℓ ^ k : ℕ) : Ē) := ⟨Nat.cast_ne_zero.mpr (pow_ne_zero k (Fact.out : ℓ.Prime).ne_zero)⟩; exact inferInstance
  obtain ⟨τ⟩ := PadicTateTwist.nonempty_linearEquiv ℓ Ē
  let e_int : rmTateModule γ ℓ →ₗ[ℤ_[ℓ]] rmTateModule γ ℓ →ₗ[ℤ_[ℓ]] ℤ_[ℓ] := (LinearMap.llcomp ℤ_[ℓ] _ _ _ τ.toLinearMap).comp (rmTateWeilPairing γ ℓ)
  let e_rat : rmRatTateModule γ ℓ →ₗ[ℚ_[ℓ]] rmRatTateModule γ ℓ →ₗ[ℚ_[ℓ]] ℚ_[ℓ] := LinearMap.liftBaseChange ℚ_[ℓ]
    (((LinearMap.liftBaseChangeEquiv ℚ_[ℓ]).toLinearMap.restrictScalars ℤ_[ℓ]).comp ((LinearMap.llcomp ℤ_[ℓ] _ _ _ (Algebra.linearMap ℤ_[ℓ] ℚ_[ℓ])).comp e_int))
  have he_tmul (a b : ℚ_[ℓ]) (x y : rmTateModule γ ℓ) : e_rat (a ⊗ₜ[ℤ_[ℓ]] x) (b ⊗ₜ[ℤ_[ℓ]] y) = a * b * algebraMap ℤ_[ℓ] ℚ_[ℓ] (e_int x y) := by
    simp only [e_rat, LinearMap.liftBaseChange_tmul, LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearEquiv.coe_coe, LinearMap.liftBaseChangeEquiv, LinearMap.smul_apply, smul_eq_mul]
    change a * (b • algebraMap ℤ_[ℓ] ℚ_[ℓ] (e_int x y)) = _; rw [smul_eq_mul, mul_assoc]
  have he_int_self (x : rmTateModule γ ℓ) : e_int x x = 0 := by simp [e_int, rmTateWeilPairing_self]
  have he_int_skew (x y : rmTateModule γ ℓ) : e_int x y + e_int y x = 0 := by
    have h := he_int_self (x + y); simp only [map_add, LinearMap.add_apply, he_int_self, zero_add, add_zero] at h; rw [add_comm]; exact h
  have he_skew (x y : rmRatTateModule γ ℓ) : e_rat x y + e_rat y x = 0 := by
    induction x using TensorProduct.inductionOn with
    | tmul a s => induction y using TensorProduct.inductionOn with
      | tmul b t => rw [he_tmul, he_tmul, mul_comm b a, ← mul_add, ← map_add, he_int_skew, map_zero, mul_zero]
      | add y₁ y₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply]; linear_combination h₁ + h₂
    | add x₁ x₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply]; linear_combination h₁ + h₂
  have hclear (u : rmRatTateModule γ ℓ) : ∃ (c : ℤ_[ℓ]) (t : rmTateModule γ ℓ), c ≠ 0 ∧ algebraMap ℤ_[ℓ] ℚ_[ℓ] c • u = 1 ⊗ₜ[ℤ_[ℓ]] t := by
    have hsmul (a : ℤ_[ℓ]) (t : rmTateModule γ ℓ) : algebraMap ℤ_[ℓ] ℚ_[ℓ] a • ((1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] t) = 1 ⊗ₜ[ℤ_[ℓ]] (a • t) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, ← Algebra.smul_def, TensorProduct.smul_tmul]
    induction u using TensorProduct.inductionOn with
    | tmul q t =>
      obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors ℤ_[ℓ]) q; refine ⟨b.1, a • t, nonZeroDivisors.ne_zero b.2, ?_⟩
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_comm, hab, ← mul_one (algebraMap ℤ_[ℓ] ℚ_[ℓ] a), ← Algebra.smul_def, TensorProduct.smul_tmul]
    | add u₁ u₂ ih₁ ih₂ =>
      obtain ⟨c₁, t₁, hc₁, h₁⟩ := ih₁; obtain ⟨c₂, t₂, hc₂, h₂⟩ := ih₂; refine ⟨c₁ * c₂, c₂ • t₁ + c₁ • t₂, mul_ne_zero hc₁ hc₂, ?_⟩
      rw [map_mul, smul_add, mul_smul, smul_comm (algebraMap ℤ_[ℓ] ℚ_[ℓ] c₁), h₁, mul_smul, h₂, hsmul, hsmul, TensorProduct.tmul_add]
  refine ⟨e_rat, ?_, ?_, ?_, ?_⟩
  · intro x; induction x using TensorProduct.inductionOn with
    | tmul a t => rw [he_tmul, he_int_self, map_zero, mul_zero]
    | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv, zero_add, add_zero]; rw [add_comm]; exact he_skew u v
  · intro x hx; obtain ⟨c, t, hc0, hct⟩ := hclear x
    have hc_ne : algebraMap ℤ_[ℓ] ℚ_[ℓ] c ≠ 0 := fun h0 ↦ hc0 (IsFractionRing.injective ℤ_[ℓ] ℚ_[ℓ] (by simpa using h0))
    have ht0 : t = 0 := rmTateWeilPairing_nondegenerate γ ℓ hMulE t fun s ↦ τ.injective <| by
      rw [map_zero]; apply IsFractionRing.injective ℤ_[ℓ] ℚ_[ℓ]; rw [map_zero]
      simpa [e_int, he_tmul, hx] using (congrArg (fun u ↦ e_rat u ((1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] s)) hct).symm
    rw [ht0, TensorProduct.tmul_zero] at hct; exact (smul_eq_zero.mp hct).resolve_left hc_ne
  · intro a x y; induction a using TensorProduct.inductionOn with
    | tmul q f =>
      obtain ⟨⟨d, s⟩, hds⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid (𝓞 F) ℤ⁰) f; obtain ⟨k, hk0, hks⟩ := s.2
      have hk_ne : (k : ℚ_[ℓ]) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hk0)
      have hkf : (k : ℚ) • f = (d : F) := by
        have : ((s : 𝓞 F) : F) = (k : F) := by rw [← hks]; simp
        rw [Rat.smul_def, Rat.cast_intCast, mul_comm]; simpa [this] using hds
      have hbal_d (u v : rmRatTateModule γ ℓ) : e_rat (((1 : ℚ_[ℓ]) ⊗ₜ[ℚ] (d : F)) • u) v = e_rat u (((1 : ℚ_[ℓ]) ⊗ₜ[ℚ] (d : F)) • v) := by
        induction u using TensorProduct.inductionOn with
        | tmul a₁ t₁ => induction v using TensorProduct.inductionOn with
          | tmul a₂ t₂ =>
            have hsm (c : ℚ_[ℓ]) (t : rmTateModule γ ℓ) : ((1 : ℚ_[ℓ]) ⊗ₜ[ℚ] (d : F)) • (c ⊗ₜ[ℤ_[ℓ]] t) = c ⊗ₜ[ℤ_[ℓ]] (d • t) := by
              rw [show c ⊗ₜ[ℤ_[ℓ]] t = c • ((1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] t) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], smul_comm, rmRat_smul_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
            rw [hsm, hsm, he_tmul, he_tmul]; congr 2; exact congrArg τ (rmTateWeilPairing_smul_left γ ℓ d t₁ t₂)
          | add v₁ v₂ hv₁ hv₂ => simp only [smul_add, map_add, hv₁, hv₂]
        | add u₁ u₂ hu₁ hu₂ => simp only [smul_add, map_add, LinearMap.add_apply, hu₁, hu₂]
      have h_mul (v : rmRatTateModule γ ℓ) : (k : ℚ_[ℓ]) • ((q ⊗ₜ[ℚ] f) • v) = q • (((1 : ℚ_[ℓ]) ⊗ₜ[ℚ] (d : F)) • v) := by
        have hk1 : (k : ℚ_[ℓ]) • ((1 : ℚ_[ℓ]) ⊗ₜ[ℚ] f) = (1 : ℚ_[ℓ]) ⊗ₜ[ℚ] (d : F) := by rw [← hkf, ← TensorProduct.smul_tmul, Rat.smul_def, Rat.cast_intCast, mul_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [show q ⊗ₜ[ℚ] f = q • ((1 : ℚ_[ℓ]) ⊗ₜ[ℚ] f) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], smul_assoc, smul_comm (k : ℚ_[ℓ]) q, ← smul_assoc (k : ℚ_[ℓ]), hk1]
      refine mul_left_cancel₀ hk_ne ?_; rw [← smul_eq_mul, ← LinearMap.smul_apply, ← map_smul, h_mul x, map_smul, LinearMap.smul_apply, hbal_d, ← map_smul, ← h_mul y, map_smul, smul_eq_mul]
    | add a₁ a₂ h₁ h₂ => simp only [add_smul, map_add, LinearMap.add_apply, h₁, h₂]
  · intro g x y; induction x using TensorProduct.inductionOn with
    | tmul a₁ t₁ => induction y using TensorProduct.inductionOn with
      | tmul a₂ t₂ =>
        rw [padicBaseChangeRep_apply, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, he_tmul, he_tmul]
        have hgal : e_int (rmGaloisRep γ ℓ g t₁) (rmGaloisRep γ ℓ g t₂) = ((cyclotomicCharacter Ē ℓ g.toRingEquiv : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • e_int t₁ t₂ := by
          simp only [e_int, LinearMap.comp_apply, LinearMap.llcomp_apply, LinearEquiv.coe_coe, rmTateWeilPairing_galois, map_smul]
        rw [hgal, smul_eq_mul, map_mul, smul_eq_mul, PadicInt.algebraMap_apply]; ring
      | add y₁ y₂ hy₁ hy₂ => simp only [map_add, smul_add, hy₁, hy₂]
    | add x₁ x₂ hx₁ hx₂ => simp only [map_add, LinearMap.add_apply, smul_add, hx₁, hx₂]

end TateWeilPairing

end Lib.NumberTheory.SemistableReduction
