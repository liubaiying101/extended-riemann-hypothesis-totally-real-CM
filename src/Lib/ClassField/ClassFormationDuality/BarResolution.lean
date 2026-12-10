module

public import TauCeti.NumberTheory.ClassFieldTheory.Formation.ClassFormation
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.SplittingModule
import Mathlib.Tactic.TypeStar
import TauCeti.NumberTheory.ClassFieldTheory.Formation.Tate.Basic
import TauCeti.RepresentationTheory.Homological.TateCohomology.SplittingModule

/-!
# Bar-resolution dualizing complex and Tate splitting module

For a finite normal layer `L` of a class formation `cf` on `(G, F)`, the splitting module
`V_L := Rep.splittingModule (L.rep F) (cf.fundamentalClass L)` fits into the canonical short
exact sequence
```
0 → A^V → V_L → I_{L.Gal} → 0
```
and the 2-extension `0 → A^V → V_L → ℤ[L.Gal] → ℤ → 0` classifying `cf.fundamentalClass L`.

This file builds:
* the layer splitting module `tateSplittingModule` and its 2-extension maps;
* the universal inhomogeneous 1-cocycle `univCocycleOne : Γ → I_Γ` and the adjunction map
  `homAugmentationIdealToCocycles₁ : (I_Γ ⟶ A) →ₗ[ℤ] Z¹(Γ, A)`;
* the truncated dualizing map `Hom_Γ(ℤ[Γ], A) → Hom_Γ(V_L, A)` and its bar-resolution comparison;
* cohomological triviality of `V_L` on all subgroups of `L.Gal` in all Tate degrees.

## References

* S. Dasgupta, M. Kakde, J. Silliman, J. Wang, *The Brumer–Stark conjecture over `ℤ`*, §5.1.
* `BS2_selfcontained_lead.md`, §3.1.
-/

@[expose] public section

open CategoryTheory Limits Rep

namespace Lib.ClassField.ClassFormationDuality

section AugmentationAdjunction

variable {Γ : Type} [Group Γ]

/-- The universal inhomogeneous `1`-cocycle `g ↦ [g] - [1]` with values in the augmentation ideal
`I_Γ`. -/
noncomputable def univCocycleOne (Γ : Type) [Group Γ] :
    Γ → (Rep.augmentationIdeal ℤ Γ).V :=
  fun g => TauCeti.AugmentationIdeal.singleSub ℤ Γ 1 g

@[simp]
theorem univCocycleOne_one : univCocycleOne Γ 1 = 0 :=
  TauCeti.AugmentationIdeal.singleSub_one ℤ Γ 1

theorem univCocycleOne_mul (g h : Γ) :
    univCocycleOne Γ (g * h) =
      (Rep.augmentationIdeal ℤ Γ).ρ g (univCocycleOne Γ h) + univCocycleOne Γ g := by
  rw [univCocycleOne, univCocycleOne, univCocycleOne,
    TauCeti.AugmentationIdeal.ρ_singleSub, sub_add_cancel]

/-- Evaluating a `Γ`-equivariant map `φ : I_Γ ⟶ A` on `univCocycleOne` yields a `1`-cocycle
in `groupCohomology.cocycles₁ A`. -/
noncomputable def homAugmentationIdealToCocycles₁ (A : Rep ℤ Γ) :
    (Rep.augmentationIdeal ℤ Γ ⟶ A) →ₗ[ℤ] groupCohomology.cocycles₁ A where
  toFun φ :=
    ⟨fun g => φ.hom (univCocycleOne Γ g),
      (groupCohomology.mem_cocycles₁_iff _).2 fun g h => by
        rw [univCocycleOne_mul, map_add, Rep.hom_comm_apply]⟩
  map_add' φ ψ := by
    ext g
    rfl
  map_smul' r φ := by
    ext g
    rfl

@[simp]
theorem homAugmentationIdealToCocycles₁_apply (A : Rep ℤ Γ)
    (φ : Rep.augmentationIdeal ℤ Γ ⟶ A) (g : Γ) :
    (homAugmentationIdealToCocycles₁ A φ).1 g = φ.hom (univCocycleOne Γ g) :=
  rfl

private theorem sum_coeff_zsmul_eq_zero {M : Type*} [AddCommGroup M]
    (x : (Rep.augmentationIdeal ℤ Γ).V) (v : M) :
    ((Rep.augmentationι ℤ Γ).hom x).coeff.sum (fun _ (c : ℤ) => c • v) = 0 := by
  have hsum : ∀ (s : Finset Γ) (c : Γ → ℤ), ∑ a ∈ s, c a • v = (∑ a ∈ s, c a) • v := by
    intro s c
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih => simp [Finset.sum_cons, ih, add_zsmul]
  rw [Finsupp.sum, hsum]
  have hs := TauCeti.AugmentationIdeal.sum_coeff_augmentationι ℤ Γ x
  rw [Finsupp.sum] at hs
  rw [hs, zero_zsmul]

private theorem augmentationIdeal_eq_sum_univCocycleOne
    (x : (Rep.augmentationIdeal ℤ Γ).V) :
    x = ((Rep.augmentationι ℤ Γ).hom x).coeff.sum fun g (c : ℤ) => c • univCocycleOne Γ g := by
  apply TauCeti.AugmentationIdeal.augmentationι_injective ℤ Γ
  rw [map_finsuppSum]
  have h1 : ∀ g (c : ℤ), (Rep.augmentationι ℤ Γ).hom (c • univCocycleOne Γ g) =
      c • MonoidAlgebra.single g (1 : ℤ) - c • MonoidAlgebra.single (1 : Γ) (1 : ℤ) := fun g c => by
    rw [map_zsmul, univCocycleOne, TauCeti.AugmentationIdeal.ι_singleSub, smul_sub]
  simp_rw [h1, Finsupp.sum_sub]
  rw [sum_coeff_zsmul_eq_zero x, sub_zero]
  have hsmul : ∀ (g : Γ) (c : ℤ),
      c • MonoidAlgebra.single g (1 : ℤ) = MonoidAlgebra.single g c := fun g c => by
    rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  have hs : ∀ (w : MonoidAlgebra ℤ Γ),
      w.coeff.sum (fun g (c : ℤ) => MonoidAlgebra.single g c) = w := fun w => by
    induction w using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb =>
      rw [MonoidAlgebra.coeff_add, Finsupp.sum_add_index' (fun _ => MonoidAlgebra.single_zero _)
        (fun _ _ _ => MonoidAlgebra.single_add _ _ _), ha, hb]
    | single g c => by_cases hc : c = 0 <;> simp [hc, Finsupp.sum_single_index]
  simp_rw [hsmul]
  exact (hs ((Rep.augmentationι ℤ Γ).hom x)).symm

private noncomputable def cocycles₁ToHomAugmentationIdeal (A : Rep ℤ Γ)
    (κ : groupCohomology.cocycles₁ A) : Rep.augmentationIdeal ℤ Γ ⟶ A :=
  let f0 : (Rep.augmentationIdeal ℤ Γ).V →+ A.V :=
    { toFun x := ((Rep.augmentationι ℤ Γ).hom x).coeff.sum fun g (c : ℤ) => c • κ g
      map_zero' := by simp
      map_add' x y := by
        rw [map_add, MonoidAlgebra.coeff_add]
        exact Finsupp.sum_add_index' (fun _ => zero_zsmul _) (fun _ _ _ => add_zsmul _ _ _) }
  let f : (Rep.augmentationIdeal ℤ Γ).V →ₗ[ℤ] A.V :=
    { toFun := f0
      map_add' := f0.map_add
      map_smul' r x := by
        have h1 := Int.cast_smul_eq_zsmul ℤ r x
        have h2 := Int.cast_smul_eq_zsmul ℤ r (f0 x)
        rw [Int.cast_id] at h1 h2
        rw [RingHom.id_apply, h1, h2, f0.map_zsmul] }
  Rep.ofHom
    { toLinearMap := f
      isIntertwining' g := LinearMap.ext fun (x : (Rep.augmentationIdeal ℤ Γ).V) => by
        change f0 ((Rep.augmentationIdeal ℤ Γ).ρ g x) = A.ρ g (f0 x)
        dsimp only [f0, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        have hcoeff :
            ((Rep.augmentationι ℤ Γ).hom ((Rep.augmentationIdeal ℤ Γ).ρ g x)).coeff =
              Finsupp.equivMapDomain (Equiv.mulLeft g) ((Rep.augmentationι ℤ Γ).hom x).coeff := by
          ext h
          rw [Rep.hom_comm_apply]
          simp [Finsupp.equivMapDomain_apply, Representation.coeff_ofMulAction]
        rw [hcoeff, Finsupp.sum_equivMapDomain]
        simp only [Equiv.coe_mulLeft, (groupCohomology.mem_cocycles₁_iff κ).1 κ.property,
          zsmul_add, Finsupp.sum_add, map_finsuppSum, map_zsmul]
        rw [sum_coeff_zsmul_eq_zero x, add_zero] }

/-- Precomposition with `univCocycleOne` is a bijection `Hom_Γ(I_Γ, A) ≃ Z¹(Γ, A)`. -/
theorem homAugmentationIdealToCocycles₁_bijective (A : Rep ℤ Γ) :
    Function.Bijective (homAugmentationIdealToCocycles₁ A) := by
  refine ⟨fun φ ψ h => ?_, fun κ => ⟨cocycles₁ToHomAugmentationIdeal A κ, ?_⟩⟩
  · ext x
    rw [augmentationIdeal_eq_sum_univCocycleOne x]
    simp only [map_finsuppSum, map_zsmul]
    exact Finsupp.sum_congr fun g _ => congrArg (_ • ·) (congrArg (fun c => c.1 g) h)
  · ext g
    change ((Rep.augmentationι ℤ Γ).hom (univCocycleOne Γ g)).coeff.sum
      (fun h (c : ℤ) => c • κ h) = κ g
    rw [univCocycleOne, TauCeti.AugmentationIdeal.ι_singleSub,
      MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
      Finsupp.sum_sub_index (fun _ _ _ => by rw [sub_zsmul, sub_eq_add_neg]),
      Finsupp.sum_single_index (zero_zsmul _),
      Finsupp.sum_single_index (zero_zsmul _)]
    simp [groupCohomology.cocycles₁_map_one]

/-- The coboundary map `Hom_Γ(ℤ[Γ], A) → Hom_Γ(I_Γ, A)` induced by `I_Γ ↪ ℤ[Γ]`. -/
noncomputable def precompAugmentationι (A : Rep ℤ Γ) :
    (Rep.leftRegular ℤ Γ ⟶ A) →ₗ[ℤ] (Rep.augmentationIdeal ℤ Γ ⟶ A) where
  toFun f := Rep.augmentationι ℤ Γ ≫ f
  map_add' _ _ := Preadditive.comp_add _ _ _ _ _ _
  map_smul' r f := Linear.comp_smul _ _ _ _ r f

/-- Under `Hom_Γ(ℤ[Γ], A) ≃ A` and `Hom_Γ(I_Γ, A) ≃ Z¹(Γ, A)`, precomposition with `I_Γ ↪ ℤ[Γ]`
is the inhomogeneous `0`-differential `a ↦ (g ↦ g • a - a)`. -/
theorem homAugmentationIdealToCocycles₁_precompAugmentationι (A : Rep ℤ Γ)
    (f : Rep.leftRegular ℤ Γ ⟶ A) (g : Γ) :
    (homAugmentationIdealToCocycles₁ A (precompAugmentationι A f)).1 g =
      A.ρ g (f.hom (MonoidAlgebra.single 1 1)) - f.hom (MonoidAlgebra.single 1 1) := by
  change f.hom ((Rep.augmentationι ℤ Γ).hom (TauCeti.AugmentationIdeal.singleSub ℤ Γ 1 g)) = _
  rw [TauCeti.AugmentationIdeal.ι_singleSub, map_sub]
  have hg : MonoidAlgebra.single g (1 : ℤ) =
      (Rep.leftRegular ℤ Γ).ρ g (MonoidAlgebra.single 1 1) := by
    simp [Rep.leftRegular]
  rw [hg, Rep.hom_comm_apply]

end AugmentationAdjunction

section TateSplitting

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {F : TauCeti.ClassFieldTheory.Formation G}

/-- The Tate splitting module `V_L` of a finite normal layer `L` in a class formation `cf`:
the middle term of the canonical short exact sequence `0 → A^V → V_L → I_{L.Gal} → 0`
classifying `cf.fundamentalClass L`. -/
noncomputable abbrev tateSplittingModule
    (cf : TauCeti.ClassFieldTheory.ClassFormation F)
    (L : TauCeti.ClassFieldTheory.NormalLayer G) : Rep ℤ L.Gal :=
  Rep.splittingModule (L.rep F) (cf.fundamentalClass L)

/-- The canonical inclusion `A^V ⟶ V_L`. -/
noncomputable def tateSplittingIncl
    (cf : TauCeti.ClassFieldTheory.ClassFormation F)
    (L : TauCeti.ClassFieldTheory.NormalLayer G) :
    L.rep F ⟶ tateSplittingModule cf L :=
  Rep.splittingModuleIncl (L.rep F) (cf.fundamentalClass L)

/-- The canonical projection `V_L ⟶ I_{L.Gal}`. -/
noncomputable def tateSplittingProj
    (cf : TauCeti.ClassFieldTheory.ClassFormation F)
    (L : TauCeti.ClassFieldTheory.NormalLayer G) :
    tateSplittingModule cf L ⟶ Rep.augmentationIdeal ℤ L.Gal :=
  Rep.splittingModuleProj (L.rep F) (cf.fundamentalClass L)

/-- The composite map `V_L ⟶ I_{L.Gal} ↪ ℤ[L.Gal]` in the Tate `2`-extension. -/
noncomputable def tateSplittingToRegular
    (cf : TauCeti.ClassFieldTheory.ClassFormation F)
    (L : TauCeti.ClassFieldTheory.NormalLayer G) :
    tateSplittingModule cf L ⟶ Rep.leftRegular ℤ L.Gal :=
  tateSplittingProj cf L ≫ Rep.augmentationι ℤ L.Gal

@[reassoc (attr := simp)]
theorem tateSplittingIncl_comp_proj
    (cf : TauCeti.ClassFieldTheory.ClassFormation F)
    (L : TauCeti.ClassFieldTheory.NormalLayer G) :
    tateSplittingIncl cf L ≫ tateSplittingProj cf L = 0 :=
  Rep.splittingModuleIncl_comp_splittingModuleProj (L.rep F) (cf.fundamentalClass L)

@[reassoc (attr := simp)]
theorem tateSplittingIncl_comp_toRegular
    (cf : TauCeti.ClassFieldTheory.ClassFormation F)
    (L : TauCeti.ClassFieldTheory.NormalLayer G) :
    tateSplittingIncl cf L ≫ tateSplittingToRegular cf L = 0 := by
  rw [tateSplittingToRegular, ← Category.assoc, tateSplittingIncl_comp_proj, zero_comp]

@[reassoc (attr := simp)]
theorem tateSplittingToRegular_comp_augmentation
    (cf : TauCeti.ClassFieldTheory.ClassFormation F)
    (L : TauCeti.ClassFieldTheory.NormalLayer G) :
    tateSplittingToRegular cf L ≫ Rep.augmentation ℤ L.Gal = 0 := by
  rw [tateSplittingToRegular, Category.assoc, Rep.augmentationι_comp_augmentation, comp_zero]

/-- The Tate splitting short complex `0 → A^V → V_L → I_{L.Gal} → 0` is short exact. -/
theorem tateSplittingModule_shortExact
    (cf : TauCeti.ClassFieldTheory.ClassFormation F)
    (L : TauCeti.ClassFieldTheory.NormalLayer G) :
    (ShortComplex.mk (tateSplittingIncl cf L) (tateSplittingProj cf L)
      (tateSplittingIncl_comp_proj cf L)).ShortExact := by
  change (ShortComplex.mk (Rep.splittingModuleIncl (L.rep F) (cf.fundamentalClass L))
    (Rep.splittingModuleProj (L.rep F) (cf.fundamentalClass L))
    (Rep.splittingModuleIncl_comp_splittingModuleProj (L.rep F) (cf.fundamentalClass L))).ShortExact
  rw [← Rep.splittingModuleSES_def]
  exact Rep.splittingModuleSES_shortExact (L.rep F) (cf.fundamentalClass L)

private noncomputable def subgroupLayerGroupCohomologyIso
    (F : TauCeti.ClassFieldTheory.Formation G) (L : TauCeti.ClassFieldTheory.NormalLayer G)
    (S : Subgroup L.Gal) (n : ℕ) :
    (L.subgroupLayer S).H F n ≅ groupCohomology (Rep.res S.subtype (L.rep F)) n :=
  groupCohomology.mapIso (L.subgroupGalEquiv S)
    (Representation.equivOfIso ((L.subgroupRestriction S).repIso F)).toLinearEquiv
    (fun g => LinearMap.ext fun v =>
      (L.isIntertwiningMap_repIso_subgroupLayer F S).isIntertwining g v) n

/-- The Tate splitting module `V_L` is cohomologically trivial: its Tate cohomology vanishes
on every subgroup of `L.Gal` in every integer degree. -/
theorem isZero_tateCohomology_tateSplittingModule
    (cf : TauCeti.ClassFieldTheory.ClassFormation F)
    (L : TauCeti.ClassFieldTheory.NormalLayer G)
    (H : Subgroup L.Gal) [Fintype H] (n : ℤ) :
    IsZero (tateCohomology (Rep.res H.subtype (tateSplittingModule cf L)) n) := by
  refine TauCeti.TateCohomology.isZero_res_splittingModule (L.rep F) (cf.fundamentalClass L)
    (fun p _ S _ => ?_) (fun p _ S _ x => ?_) (fun p _ S _ => ?_) (fun p _ S _ => ?_) H n
  · have := cf.h1_subgroupLayer L S
    exact (ModuleCat.isZero_of_subsingleton _).of_iso
      (subgroupLayerGroupCohomologyIso F L S 1).symm
  · have hmap : groupCohomology.map S.subtype (𝟙 (Rep.res S.subtype (L.rep F))) 2 ≫
        (subgroupLayerGroupCohomologyIso F L S 2).inv =
          (L.subgroupRestriction S).cohomologyRes F 2 := by
      rw [subgroupLayerGroupCohomologyIso, groupCohomology.mapIso_inv,
        ← groupCohomology.map_comp, TauCeti.ClassFieldTheory.LayerRestriction.cohomologyRes_def]
      refine groupCohomology.map_congr (L.galHom_subgroupRestriction S).symm ?_ 2
      ext y
      simp [Representation.equivOfIso]
    have hmap2 : (L.subgroupRestriction S).cohomologyRes F 2 ≫
        (subgroupLayerGroupCohomologyIso F L S 2).hom =
          groupCohomology.map S.subtype (𝟙 (Rep.res S.subtype (L.rep F))) 2 := by
      rw [← Iso.eq_comp_inv, hmap]
    obtain ⟨m, hm⟩ := cf.fundamentalClass_restrict_generates L S
      ((subgroupLayerGroupCohomologyIso F L S 2).inv x)
    refine ⟨m, ?_⟩
    have hms := Int.cast_smul_eq_zsmul ℤ m
      ((groupCohomology.map S.subtype (𝟙 (Rep.res S.subtype (L.rep F))) 2)
        (cf.fundamentalClass L))
    rw [Int.cast_id] at hms
    rw [hms, ← hmap2, ModuleCat.comp_apply, ← map_zsmul, ← hm, ← ModuleCat.comp_apply,
      Iso.inv_hom_id, ModuleCat.id_apply]
  · have : NeZero (Nat.card S) := ⟨Nat.card_pos.ne'⟩
    exact Finite.of_equiv _ (Int.quotientSpanNatEquivZMod (Nat.card S)).symm.toEquiv
  · have h1 := Nat.card_congr (subgroupLayerGroupCohomologyIso F L S 2).toLinearEquiv.toEquiv
    have h2 := Nat.card_congr (Int.quotientSpanNatEquivZMod (Nat.card S)).toEquiv
    rw [← h1, cf.card_H2_subgroupLayer L S, h2, Nat.card_zmod]

/-- The dualizing map `Hom_{ℤ[Γ]}(ℤ[Γ], A) → Hom_{ℤ[Γ]}(V_L, A)` obtained by precomposing
with `tateSplittingToRegular cf L`. -/
noncomputable def dualizingTruncDifferential
    (cf : TauCeti.ClassFieldTheory.ClassFormation F)
    (L : TauCeti.ClassFieldTheory.NormalLayer G) (A : Rep ℤ L.Gal) :
    (Rep.leftRegular ℤ L.Gal ⟶ A) →ₗ[ℤ] (tateSplittingModule cf L ⟶ A) where
  toFun f := tateSplittingToRegular cf L ≫ f
  map_add' _ _ := Preadditive.comp_add _ _ _ _ _ _
  map_smul' r f := Linear.comp_smul _ _ _ _ r f

/-- Existence of a `Rep ℤ L.Gal`-morphism from the degree `≤ 2` bar resolution
`ℤ[Γ³] → ℤ[Γ²] → ℤ[Γ]` to the Tate `2`-extension `A^V → V_L → ℤ[Γ]` lifting `id : ℤ[Γ] → ℤ[Γ]`
(DKSW §5.1). -/
theorem exists_barResolutionComparison
    (cf : TauCeti.ClassFieldTheory.ClassFormation F)
    (L : TauCeti.ClassFieldTheory.NormalLayer G) :
    ∃ (φ₁ : (Rep.barComplex ℤ L.Gal).X 1 ⟶ tateSplittingModule cf L)
      (φ₂ : (Rep.barComplex ℤ L.Gal).X 2 ⟶ L.rep F),
      φ₁ ≫ tateSplittingToRegular cf L =
        (Rep.barComplex ℤ L.Gal).d 1 0 ≫
          (Rep.freeLift ℤ L.Gal (Rep.leftRegular ℤ L.Gal) fun _ => MonoidAlgebra.single 1 1) ∧
      φ₂ ≫ tateSplittingIncl cf L = (Rep.barComplex ℤ L.Gal).d 2 1 ≫ φ₁ := by
  let φ₀ : (Rep.barComplex ℤ L.Gal).X 0 ⟶ Rep.leftRegular ℤ L.Gal :=
    Rep.freeLift ℤ L.Gal (Rep.leftRegular ℤ L.Gal) fun _ => MonoidAlgebra.single 1 1
  have hφ₀ : φ₀ ≫ Rep.augmentation ℤ L.Gal = (Rep.barResolution ℤ L.Gal).π.f 0 := by
    refine Rep.free_ext ℤ L.Gal _ _ _ fun x => ?_
    change (Rep.augmentation ℤ L.Gal).hom (φ₀.hom (Finsupp.single x (MonoidAlgebra.single 1 1))) = _
    have hlift : φ₀.hom (Finsupp.single x (MonoidAlgebra.single 1 1)) =
        MonoidAlgebra.single 1 1 := by
      simp [φ₀]
    have haug : (Rep.augmentation ℤ L.Gal).hom (MonoidAlgebra.single (1 : L.Gal) (1 : ℤ)) = 1 := by
      simp
    rw [hlift, haug]
    exact (TauCeti.Rep.barResolution_π_f_zero_single (k := ℤ) (G := L.Gal) x 1 1).symm
  have hdφ₀ : ((Rep.barComplex ℤ L.Gal).d 1 0 ≫ φ₀) ≫ Rep.augmentation ℤ L.Gal = 0 := by
    rw [Category.assoc, hφ₀]
    have hcomm := ((Rep.barResolution ℤ L.Gal).π.comm 1 0).symm
    change (Rep.barComplex ℤ L.Gal).d 1 0 ≫ (Rep.barResolution ℤ L.Gal).π.f 0 = _ at hcomm
    have h1 : (Rep.barResolution ℤ L.Gal).π.f 1 = 0 := by simp
    rw [hcomm, h1, zero_comp]
    rfl
  let l := KernelFork.IsLimit.lift' (Rep.augmentationιIsKernel ℤ L.Gal)
    ((Rep.barComplex ℤ L.Gal).d 1 0 ≫ φ₀) hdφ₀
  let ψ₁ : (Rep.barComplex ℤ L.Gal).X 1 ⟶ Rep.augmentationIdeal ℤ L.Gal := l.val
  have hψ₁ : ψ₁ ≫ Rep.augmentationι ℤ L.Gal = (Rep.barComplex ℤ L.Gal).d 1 0 ≫ φ₀ := by
    simpa only [Fork.ι_ofι] using l.property
  have : Projective ((Rep.barComplex ℤ L.Gal).X 1) :=
    (Rep.barResolution ℤ L.Gal).projective 1
  have : Epi (tateSplittingProj cf L) := (tateSplittingModule_shortExact cf L).epi_g
  let φ₁ : (Rep.barComplex ℤ L.Gal).X 1 ⟶ tateSplittingModule cf L :=
    Projective.factorThru ψ₁ (tateSplittingProj cf L)
  have hφ₁ : φ₁ ≫ tateSplittingProj cf L = ψ₁ :=
    Projective.factorThru_comp ψ₁ (tateSplittingProj cf L)
  have hcomp : ((Rep.barComplex ℤ L.Gal).d 2 1 ≫ φ₁) ≫ tateSplittingProj cf L = 0 := by
    rw [← cancel_mono (Rep.augmentationι ℤ L.Gal)]
    calc (((Rep.barComplex ℤ L.Gal).d 2 1 ≫ φ₁) ≫ tateSplittingProj cf L) ≫
          Rep.augmentationι ℤ L.Gal
        = (Rep.barComplex ℤ L.Gal).d 2 1 ≫ (φ₁ ≫ tateSplittingProj cf L) ≫
            Rep.augmentationι ℤ L.Gal := by simp only [Category.assoc]
      _ = ((Rep.barComplex ℤ L.Gal).d 2 1 ≫ (Rep.barComplex ℤ L.Gal).d 1 0) ≫ φ₀ := by
          rw [hφ₁, hψ₁, Category.assoc]
      _ = 0 ≫ Rep.augmentationι ℤ L.Gal := by
          rw [HomologicalComplex.d_comp_d, zero_comp, zero_comp]
  have hex := (tateSplittingModule_shortExact cf L).exact
  have : Mono (tateSplittingIncl cf L) := (tateSplittingModule_shortExact cf L).mono_f
  obtain ⟨φ₂, hφ₂⟩ := hex.lift' ((Rep.barComplex ℤ L.Gal).d 2 1 ≫ φ₁) hcomp
  refine ⟨φ₁, φ₂, ?_, hφ₂⟩
  rw [tateSplittingToRegular, ← Category.assoc, hφ₁, hψ₁]

/-- The connecting map `H¹(L.Gal, I_{L.Gal}) → H²(L.Gal, A^V)` of the splitting sequence sends the
canonical generator of `H¹(L.Gal, I_{L.Gal}) ≃ ℤ / [K : F]ℤ` to `cf.fundamentalClass L`, agreeing
with cup product against `cf.fundamentalClass L`. -/
theorem connecting_tateSplitting_eq_fundamentalClass
    (cf : TauCeti.ClassFieldTheory.ClassFormation F)
    (L : TauCeti.ClassFieldTheory.NormalLayer G) :
    ∃ x : groupCohomology (Rep.augmentationIdeal ℤ L.Gal) 1,
      groupCohomology.δ (tateSplittingModule_shortExact cf L) 1 2 rfl x =
        cf.fundamentalClass L := by
  have hex := (ShortComplex.moduleCat_exact_iff _).1
    (groupCohomology.mapShortComplex₁_exact (tateSplittingModule_shortExact cf L) (i := 1)
      (j := 2) rfl)
  exact hex (cf.fundamentalClass L) (Rep.map_splittingModuleIncl_eq_zero (L.rep F)
    (cf.fundamentalClass L))

end TateSplitting

end Lib.ClassField.ClassFormationDuality
