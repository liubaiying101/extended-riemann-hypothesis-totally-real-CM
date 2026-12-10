module

public import Lib.General.Groups.RationalGL2.BorelFiniteGen
public import Lib.General.Groups.RationalGL2.BorelTwistCocycle
public import Lib.General.Groups.RationalGL2.ClebschGordan
public import Lib.General.Groups.RationalGL2.ExtCohomology
public import Lib.General.Groups.RationalGL2.GoodFiltrationAny
public import Lib.General.Groups.RationalGL2.TiltingFieldHelper3
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Lib.General.Groups.RationalGL2.BorelWeightBound
import Lib.General.Groups.RationalGL2.LerayDegZero
import Lib.General.Groups.RationalGL2.LerayDegeneration
import Lib.General.Groups.RationalGL2.NablaSymPow
import Lib.General.Groups.RationalGL2.TiltingFieldHelper2
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.Lemma

/-!
# Field-level helpers for BS2 Lemma 7.8
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

open TiltingFieldHelper

section FieldLevelHelpers

/-- When `2` is a unit in a field `k`, `Δ₀(2) ≅ ∇₀(2)` (via the nondegenerate symmetric bilinear
form on `Sym²(std)`). -/
theorem weylSL_one_iso_nablaSL_one_of_isUnit_two (k : Type u) [Field k] (h2 : IsUnit (2 : k)) :
    Nonempty (weylSL k 1 ≅ nablaSL k 1) :=
  ⟨weylSL_one_iso_nablaSL_one_iso k h2⟩

/-- Field-level vanishing for `i > j` on any dominant costandard module `∇(a, b)` (`a ≤ b`). -/
theorem borelCohomology_nabla_twist_subsingleton_of_gt (k : Type u) [Field k]
    {a b : ℤ} (hab : a ≤ b) (j : ℕ) {i : ℕ} (hi : j < i) :
    Subsingleton (borelCohomology k (twistBModule k (nablaWeight k a b) (j : ℤ)) i) := by
  by_cases hj0 : j = 0
  · subst hj0
    have := resBCohomology_isIso_of_flat k (nablaWeight k a b) i
    let e : borelCohomology k (twistBModule k (nablaWeight k a b) 0) i ≅
        gl2Cohomology k (nablaWeight k a b) i :=
      (borelCohomologyFunctor k i).mapIso (twistBModuleZeroIso k (nablaWeight k a b)) ≪≫
        (asIso (resBCohomology k (nablaWeight k a b) i)).symm
    have hZ := Limits.IsZero.of_iso (gl2Cohomology_nablaWeight_isZero_of_pos k hab hi) e
    exact ⟨fun x y ↦ by
      have hx := congrFun (congrArg (fun g : _ ⟶ _ ↦ (g : _ → _)) (hZ.eq_of_src (𝟙 _) 0)) x
      have hy := congrFun (congrArg (fun g : _ ⟶ _ ↦ (g : _ → _)) (hZ.eq_of_src (𝟙 _) 0)) y
      exact hx.trans hy.symm⟩
  · by_cases hab0 : a = 0 ∧ b = 0
    · rcases hab0 with ⟨rfl, rfl⟩
      let eB := (twistBModuleMapIso (Classical.choice (nabla_zero_iso_trivial k)) (j : ℤ)).trans
        (twistBModuleTrivialIso k (j : ℤ))
      have hsub : Subsingleton (borelCohomology k (charModule k (j : ℤ) (-(j : ℤ))) i) := by
        refine borelCohomology_subsingleton_of_weight_bound k _ i fun c hc ↦ ?_
        refine borelWeightSpace_subsingleton_of_mem_tWeightSpace k _
          (a₀ := (j : ℤ)) (b₀ := -(j : ℤ)) (fun m ↦ ?_) (Or.inl (by omega))
        rw [mem_tWeightSpace]
        change (TensorProduct.map LinearMap.id (bToT k).hom.toLinearMap)
          (m ⊗ₜ[k] (weightChar k (j : ℤ) (-(j : ℤ)) : OB k)) = _
        rw [TensorProduct.map_tmul, LinearMap.id_apply]
        change m ⊗ₜ[k] (bToT k).hom (weightChar k (j : ℤ) (-(j : ℤ)) : OB k) = _
        rw [bToT_weightChar]
      exact @Equiv.subsingleton _ _ ((borelCohomologyFunctor k i).mapIso eB).toLinearEquiv.toEquiv hsub
    · exact borelCohomology_nabla_twist_subsingleton_of_ne_zero k hab hab0
        (j := j) (i := i) (Nat.one_le_iff_ne_zero.mpr hj0) (le_of_lt hi)

/-- Field-level vanishing `Hʲ(B_k, ∇(a, b)(j)) = 0` for `j ≥ 2` whenever `2` is a unit in `k`. -/
theorem borelCohomology_nabla_twist_subsingleton_of_isUnit_two (k : Type u) [Field k]
    (h2 : IsUnit (2 : k)) {a b : ℤ} (hab : a ≤ b) {j : ℕ} (hj : 2 ≤ j) :
    Subsingleton (borelCohomology k (twistBModule k (nablaWeight k a b) (j : ℤ)) j) := by
  by_cases hab0 : a = 0 ∧ b = 0
  · rcases hab0 with ⟨rfl, rfl⟩
    let eB := (twistBModuleMapIso (Classical.choice (nabla_zero_iso_trivial k)) (j : ℤ)).trans
      (twistBModuleTrivialIso k (j : ℤ))
    exact @Equiv.subsingleton _ _ ((borelCohomologyFunctor k j).mapIso eB).toLinearEquiv.toEquiv
      (borelCohomology_char_subsingleton_of_ge_two_of_isUnit_two k hj h2)
  · exact borelCohomology_nabla_twist_subsingleton_of_ne_zero k hab hab0 (j := j) (i := j) (by omega) le_rfl

private lemma gl2H0ToBorelTwist_surjective_of_iso {k : Type u} [Field k] {V W : GL2Mod k}
    (e : V ≅ W) {j : ℕ} (hW : Function.Surjective (gl2H0ToBorelTwist k W j)) :
    Function.Surjective (gl2H0ToBorelTwist k V j) := by
  intro y
  let eB := (borelCohomologyFunctor k j).mapIso (twistBModuleMapIso e (j : ℤ))
  obtain ⟨x, hx⟩ := hW (eB.hom.hom y)
  let x' : (gl2CohomologyFunctor k 0).obj W := x
  let out : gl2Cohomology k V 0 := ((gl2CohomologyFunctor k 0).map e.inv).hom x'
  refine ⟨out, ?_⟩
  have hnat : gl2H0ToBorelTwist k V j out =
      ((borelCohomologyFunctor k j).map (twistBModuleMap k e.inv (j : ℤ))).hom (gl2H0ToBorelTwist k W j x) :=
    LinearMap.congr_fun (gl2H0ToBorelTwist_naturality k e.inv j) x
  rw [hnat, hx]
  exact congrArg (fun k ↦ k.hom y) eB.hom_inv_id

/-- Over any field `k`, `gl2H0ToBorelTwist k V j : H⁰(GL₂_k, V) →ₗ[k] Hʲ(B_k, V(j))` is surjective
for every good-filtration module `V` and every `j ≥ 2`. -/
theorem gl2H0ToBorelTwist_surjective_of_hasGoodFiltration (k : Type u) [Field k]
    {V : GL2Mod k} (hV : HasGoodFiltration k V) {j : ℕ} (hj : 2 ≤ j) :
    Function.Surjective (gl2H0ToBorelTwist k V j) := by
  induction hV with
  | @zero V₀ h =>
    intro y
    have hz : ∀ t : (resB k).obj V₀ ⊗[k] charModule k (j : ℤ) (-(j : ℤ)), t = 0 := fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | add a b ha hb => rw [ha, hb, add_zero]
      | tmul v r =>
        have hv0 : (v : V₀) = 0 :=
          congrFun (congrArg (fun g : _ ⟶ _ ↦ (g : _ → _)) (h.eq_of_src (𝟙 _) 0)) v
        change (v : V₀) ⊗ₜ[k] r = 0
        rw [hv0, TensorProduct.zero_tmul]
    have hsub : Subsingleton (twistBModule k V₀ (j : ℤ)) :=
      ⟨fun (x y : (resB k).obj V₀ ⊗[k] charModule k (j : ℤ) (-(j : ℤ))) ↦ (hz x).trans (hz y).symm⟩
    have hZ : Limits.IsZero (twistBModule k V₀ (j : ℤ)) :=
      ⟨fun Y ↦ ⟨⟨⟨0⟩, fun g ↦ TauCeti.Comodule.Hom.ext fun x ↦ by
        rw [Subsingleton.elim x 0, map_zero]; rfl⟩⟩,
       fun Y ↦ ⟨⟨⟨0⟩, fun g ↦ TauCeti.Comodule.Hom.ext fun y ↦ Subsingleton.elim _ _⟩⟩⟩
    have hZB := (borelCohomologyFunctor k j).map_isZero hZ
    refine ⟨0, ?_⟩
    have hy0 := congrFun (congrArg (fun g : _ ⟶ _ ↦ (g : _ → _)) (hZB.eq_of_src (𝟙 _) 0)) y
    rw [map_zero]; exact hy0.symm
  | @nabla V a b hab e =>
    refine gl2H0ToBorelTwist_surjective_of_iso e ?_
    by_cases hab0 : a = 0 ∧ b = 0
    · rcases hab0 with ⟨rfl, rfl⟩
      exact gl2H0ToBorelTwist_surjective_of_iso (Classical.choice (nabla_zero_iso_trivial k))
        (gl2H0ToBorelTwist_trivial_surjective k j)
    · have _ := borelCohomology_nabla_twist_subsingleton_of_ne_zero k hab hab0 (j := j) (i := j) (by omega) le_rfl
      intro y; exact ⟨0, Subsingleton.elim _ _⟩
  | @ext V S hS h₁ _ e ih₁ ih₃ =>
    refine gl2H0ToBorelTwist_surjective_of_iso e ?_
    have hTop : Function.Surjective ((gl2CohomologyFunctor k 0).map S.g).hom := by
      have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
        (TauCeti.Comodule.Cohomology.mapShortComplex₃_exact (R := k) (H := OGL2 k) hS (i := 0) (j := 1) rfl)
      have hZ1 := gl2Cohomology_isZero_of_hasGoodFiltration k h₁ Nat.one_pos
      intro x₃; refine (hex x₃).1 ?_
      exact congrFun (congrArg (fun g : _ ⟶ _ ↦ (g : _ → _)) (hZ1.eq_of_src (𝟙 _) 0)) _
    have hfg : twistBModuleMap k S.f (j : ℤ) ≫ twistBModuleMap k S.g (j : ℤ) = 0 :=
      TauCeti.ComoduleCat.hom_ext k (OB k) (LinearMap.congr_fun
        (TensorProduct.ext' (M := (resB k).obj S.X₁) (N := charModule k (j : ℤ) (-(j : ℤ))) fun v r ↦ by
          have h0 : S.g (S.f v) = 0 := congrFun (congrArg (fun g : _ ⟶ _ ↦ (g : _ → _)) S.zero) v
          change (S.g (S.f v) : S.X₃) ⊗ₜ[k] r = 0
          rw [h0, TensorProduct.zero_tmul]))
    let S' := ShortComplex.mk (twistBModuleMap k S.f (j : ℤ)) (twistBModuleMap k S.g (j : ℤ)) hfg
    have hS' : S'.ShortExact := by
      have hfn := S.comoduleCat_exact_iff_function_exact.1 hS.exact
      exact TauCeti.ComoduleCat.shortComplex_shortExact S'
        (rTensor_exact (charModule k (j : ℤ) (-(j : ℤ))) hfn hS.comoduleCat_surjective_g)
        (Module.Flat.rTensor_preserves_injective_linearMap _ hS.comoduleCat_injective_f)
        (LinearMap.rTensor_surjective _ hS.comoduleCat_surjective_g)
    have hBot : Function.Exact ((borelCohomologyFunctor k j).map S'.f).hom
        ((borelCohomologyFunctor k j).map S'.g).hom :=
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
        (TauCeti.Comodule.Cohomology.mapShortComplex₂_exact (R := k) (H := OB k) hS' j)
    intro y
    obtain ⟨x₃, hx₃⟩ := ih₃ (((borelCohomologyFunctor k j).map S'.g).hom y)
    obtain ⟨x₂, hx₂⟩ := hTop x₃
    let x₂' : gl2Cohomology k S.X₂ 0 := x₂
    have hnatG : gl2H0ToBorelTwist k S.X₃ j (((gl2CohomologyFunctor k 0).map S.g).hom x₂) =
        ((borelCohomologyFunctor k j).map S'.g).hom (gl2H0ToBorelTwist k S.X₂ j x₂') :=
      LinearMap.congr_fun (gl2H0ToBorelTwist_naturality k S.g j) x₂
    let y' : (borelCohomologyFunctor k j).obj S'.X₂ := y
    let b₂ : (borelCohomologyFunctor k j).obj S'.X₂ := gl2H0ToBorelTwist k S.X₂ j x₂'
    have hsub_eq : ((borelCohomologyFunctor k j).map S'.g).hom (y' - b₂) =
        ((borelCohomologyFunctor k j).map S'.g).hom y' -
          ((borelCohomologyFunctor k j).map S'.g).hom b₂ := map_sub _ y' b₂
    have hzero : ((borelCohomologyFunctor k j).map S'.g).hom (y' - b₂) = 0 := by
      rw [hsub_eq, ← hnatG, hx₂, hx₃, sub_self]
    obtain ⟨y₁, hy₁⟩ := (hBot _).1 hzero
    obtain ⟨x₁, hx₁⟩ := ih₁ y₁
    let fx₁ : gl2Cohomology k S.X₂ 0 := ((gl2CohomologyFunctor k 0).map S.f).hom x₁
    have hnatF : gl2H0ToBorelTwist k S.X₂ j fx₁ =
        ((borelCohomologyFunctor k j).map S'.f).hom (gl2H0ToBorelTwist k S.X₁ j x₁) :=
      LinearMap.congr_fun (gl2H0ToBorelTwist_naturality k S.f j) x₁
    refine ⟨x₂' + fx₁, ?_⟩
    have hy₁' : gl2H0ToBorelTwist k S.X₂ j fx₁ =
        y - gl2H0ToBorelTwist k S.X₂ j x₂' :=
      hnatF.trans ((congrArg ((borelCohomologyFunctor k j).map S'.f).hom hx₁).trans hy₁)
    rw [map_add (gl2H0ToBorelTwist k S.X₂ j), hy₁', add_sub_cancel]

end FieldLevelHelpers

end RationalGL2
