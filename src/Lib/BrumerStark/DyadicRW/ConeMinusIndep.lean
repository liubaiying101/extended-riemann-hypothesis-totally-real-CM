module

public import Lib.BrumerStark.DyadicRW.ConeExactIncl
import Lib.BrumerStark.RitterWeiss.CocycleDualityRigid
import Mathlib.Tactic.Lemma

/-!
# Independence of `DyadicCone` from the Splitting Maps `ψ_v`

For two `DyadicPlaceChoice`s with the same chosen primes `wFin`, the cones are isomorphic
compatibly with `coneIncl` and `coneProj` (via `H¹(D_v, C_H) = 0`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open Lib.BrumerStark.RitterWeiss
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative Pointwise AdicCompletionExtension AdeleGaloisAction

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace Lib.BrumerStark.DyadicRW

section SplittingIndependence

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H] [IsGalois F H]

/-- Independence of `DyadicCone` from the choice of local-to-global splitting maps `ψ_v` for the
same chosen primes `wFin` (via `H¹(D_v, C_H) = 0`), preserving `coneIncl` and `coneProj`. -/
theorem exists_dyadicCone_equiv_of_same_wFin (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (C₁ C₂ : DyadicPlaceChoice F H) (hw : C₁.wFin = C₂.wFin) :
    ∃ e : DyadicCone F H S T C₁ ≃ₗ[MonoidAlgebra ℤ (GalG F H)] DyadicCone F H S T C₂,
      e.toLinearMap ∘ₗ coneIncl F H S T C₁ = coneIncl F H S T C₂ ∧
      coneProj F H S T C₂ ∘ₗ e.toLinearMap = coneProj F H S T C₁ := by
  classical
  rcases C₁ with ⟨w₁, ψ₁, h1i, h1p⟩
  rcases C₂ with ⟨w₂, ψ₂, h2i, h2p⟩
  dsimp only at hw; subst hw
  let C₁ : DyadicPlaceChoice F H := ⟨w₁, ψ₁, h1i, h1p⟩
  let C₂ : DyadicPlaceChoice F H := ⟨w₁, ψ₂, h2i, h2p⟩
  let inclG := repHomAsLinear (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H))
  have hc_ex (v : HeightOneSpectrum (𝓞 F)) :
      ∃ c : (ideleClassRep F H).ρ.asModule,
        ∀ x : (letI := (w₁ v).2; localSplittingModule (F := F) (H := H) v (w₁ v).1).V,
          (globalSplittingModule F H).ρ.asModuleEquiv.symm ((ψ₁ v).hom x) -
            (globalSplittingModule F H).ρ.asModuleEquiv.symm ((ψ₂ v).hom x) =
            splittingToGroupRing F H
              ((globalSplittingModule F H).ρ.asModuleEquiv.symm ((ψ₁ v).hom x)) • inclG c :=
    letI := (w₁ v).2
    rwCocycle_exists_splittingDiff_elem F H v (w₁ v).1 (ψ₁ v) (ψ₂ v) ((h1i v).trans (h2i v).symm) (h1p v) (h2p v)
  choose c hc using hc_ex
  let corr : (S → MonoidAlgebra ℤ (GalG F H)) →ₗ[MonoidAlgebra ℤ (GalG F H)]
      (globalSplittingModule F H).ρ.asModule :=
    { toFun := fun b ↦ ∑ v : S, b v • inclG (c v.1)
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum] }
  let ΦAmb : coneAmbient F H S ≃ₗ[MonoidAlgebra ℤ (GalG F H)] coneAmbient F H S :=
    { toFun := fun p ↦ (p.1 + corr p.2, p.2)
      invFun := fun p ↦ (p.1 - corr p.2, p.2)
      left_inv := fun p ↦ Prod.ext (add_sub_cancel_right _ _) rfl
      right_inv := fun p ↦ Prod.ext (sub_add_cancel _ _) rfl
      map_add' := fun _ _ ↦ Prod.ext (by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel) rfl
      map_smul' := fun _ _ ↦ Prod.ext (by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add]; rfl) rfl }
  have hΦ_diff (p : coneAmbient F H S) : coneDiff₁ F H S (ΦAmb p) = coneDiff₁ F H S p := by
    change splittingToGroupRing F H (p.1 + corr p.2) + ∑ v : S, p.2 v =
      splittingToGroupRing F H p.1 + ∑ v : S, p.2 v
    have hsplit_corr : splittingToGroupRing F H (corr p.2) = 0 := by
      simp only [corr, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, smul_eq_mul]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      have h0 : splittingToGroupRing F H (inclG (c v.1)) = 0 := by
        have hz := (ideleClassToConeKer F H S (c v.1)).2
        rw [LinearMap.mem_ker] at hz; simpa [ideleClassToConeKer, coneDiff₁, inclG] using hz
      rw [h0, mul_zero]
    rw [map_add, hsplit_corr, add_zero]
  let ΦKer : coneKer F H S ≃ₗ[MonoidAlgebra ℤ (GalG F H)] coneKer F H S :=
    { toFun := fun z ↦ ⟨ΦAmb z.1, by rw [LinearMap.mem_ker, hΦ_diff]; exact z.2⟩
      invFun := fun z ↦ ⟨ΦAmb.symm z.1, by
        rw [LinearMap.mem_ker, ← hΦ_diff (ΦAmb.symm z.1), ΦAmb.apply_symm_apply]; exact z.2⟩
      left_inv := fun z ↦ Subtype.ext (ΦAmb.symm_apply_apply z.1)
      right_inv := fun z ↦ Subtype.ext (ΦAmb.apply_symm_apply z.1)
      map_add' := fun z₁ z₂ ↦ Subtype.ext (ΦAmb.map_add z₁.1 z₂.1)
      map_smul' := fun r z ↦ Subtype.ext (ΦAmb.map_smul r z.1) }
  have hΦ_idele (j : (ideleClassRep F H).ρ.asModule) :
      ΦKer (ideleClassToConeKer F H S j) = ideleClassToConeKer F H S j :=
    Subtype.ext (Prod.ext (by change inclG j + corr 0 = inclG j; rw [map_zero, add_zero]) rfl)
  have hΦ_local (v : S) (x : letI := (w₁ v.1).2;
      (localSplittingModule (F := F) (H := H) v.1 (w₁ v.1).1).V) :
      ΦKer (localRelElem F H S C₁ v x) = localRelElem F H S C₂ v x := by
    let y₁ := (globalSplittingModule F H).ρ.asModuleEquiv.symm ((ψ₁ v.1).hom x)
    let y₂ := (globalSplittingModule F H).ρ.asModuleEquiv.symm ((ψ₂ v.1).hom x)
    have hsp : splittingToGroupRing F H y₁ = splittingToGroupRing F H y₂ := by
      have hp := ConcreteCategory.congr_hom ((h1p v.1).trans (h2p v.1).symm) x
      change (Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H)).hom ((ψ₁ v.1).hom x) =
        (Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H)).hom ((ψ₂ v.1).hom x) at hp
      change leftRegularAsModuleEquiv (GalG F H) (repHomAsLinear _ y₁) =
        leftRegularAsModuleEquiv (GalG F H) (repHomAsLinear _ y₂)
      rw [leftRegularAsModuleEquiv_apply, leftRegularAsModuleEquiv_apply,
        repHomAsLinear_apply, repHomAsLinear_apply, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply]
      change (Rep.augmentationι ℤ (GalG F H)).hom ((Rep.splittingModuleProj _ _).hom ((ψ₁ v.1).hom x)) =
        (Rep.augmentationι ℤ (GalG F H)).hom ((Rep.splittingModuleProj _ _).hom ((ψ₂ v.1).hom x))
      rw [hp]
    apply Subtype.ext; apply Prod.ext
    · change y₁ + ∑ v' : S, (-Pi.single (M := fun _ : S ↦ MonoidAlgebra ℤ (GalG F H)) v
          (splittingToGroupRing F H y₁)) v' • inclG (c v'.1) = y₂
      simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
      rw [Finset.sum_eq_single v (fun v' _ hv' ↦ by simp [hv']) (fun hv ↦ absurd (Finset.mem_univ v) hv)]
      simp only [Pi.single_eq_same]
      rw [← hc v.1 x]; abel
    · change -Pi.single (M := fun _ : S ↦ MonoidAlgebra ℤ (GalG F H)) v (splittingToGroupRing F H y₁) =
        -Pi.single (M := fun _ : S ↦ MonoidAlgebra ℤ (GalG F H)) v (splittingToGroupRing F H y₂)
      rw [hsp]
  have hrel_map : (coneRelSubmodule F H S T C₁).map ΦKer.toLinearMap =
      coneRelSubmodule F H S T C₂ := by
    rw [coneRelSubmodule, coneRelSubmodule, Submodule.map_span]
    congr 1; ext z; constructor
    · rintro ⟨_, (⟨j, rfl⟩ | ⟨v, x, rfl⟩), rfl⟩
      · exact Or.inl ⟨j, (hΦ_idele (repHomAsLinear (smoothSIdelesToIdeleClass F H S T) j)).symm⟩
      · exact Or.inr ⟨v, x, hΦ_local v x⟩
    · rintro (⟨j, rfl⟩ | ⟨v, x, rfl⟩)
      · exact ⟨_, Or.inl ⟨j, rfl⟩, hΦ_idele (repHomAsLinear (smoothSIdelesToIdeleClass F H S T) j)⟩
      · exact ⟨_, Or.inr ⟨v, x, rfl⟩, hΦ_local v x⟩
  let e := Submodule.Quotient.equiv (coneRelSubmodule F H S T C₁) (coneRelSubmodule F H S T C₂)
    ΦKer hrel_map
  refine ⟨e, LinearMap.ext fun cl ↦ ?_, LinearMap.ext fun q ↦ ?_⟩
  · obtain ⟨j, rfl⟩ := ideleClassToRayClassSLinear_surjective F H S T cl
    have hincl (C : DyadicPlaceChoice F H) :
        coneIncl F H S T C (ideleClassToRayClassSLinear F H S T j) =
          Submodule.Quotient.mk (ideleClassToConeKer F H S j) := by simp [coneIncl]
    rw [LinearMap.comp_apply, hincl C₁, hincl C₂]
    exact (Submodule.Quotient.equiv_apply _ _ _ _ _).trans (congrArg Submodule.Quotient.mk (hΦ_idele j))
  · induction q using Submodule.Quotient.induction_on with | _ z =>
    rw [LinearMap.comp_apply]; change coneProj F H S T C₂ (e (Submodule.Quotient.mk z)) = _
    rw [Submodule.Quotient.equiv_apply]; rfl

end SplittingIndependence

end Lib.BrumerStark.DyadicRW
