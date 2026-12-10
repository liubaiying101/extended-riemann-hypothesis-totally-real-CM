module

public import Lib.General.Groups.RationalGL2.FixedFunctor
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.LongExactSequence
public import TauCeti.Algebra.Coalgebra.Comodule.EnoughInjectives
import Lib.General.Groups.RationalGL2.CofreeAcyclicity
import Lib.General.Groups.RationalGL2.RightDerivedNaturality
import Mathlib.Tactic.Lemma

/-!
# Hochschild cohomology vs right derived functors of invariants
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace RationalGL2

universe u

section Comparison

variable (R : Type u) [CommRing R] (H : Type u) [Ring H] [Bialgebra R H] [Module.Flat R H]

private noncomputable abbrev cofreeShortComplex (M : TauCeti.ComoduleCat.{u, u, u} R H) :
    ShortComplex (TauCeti.ComoduleCat.{u, u, u} R H) :=
  let η := (TauCeti.ComoduleCat.cofreeAdjunction R H).unit
  ShortComplex.mk (η.app M) (Limits.cokernel.π (η.app M)) (Limits.cokernel.condition _)

private lemma cofreeShortComplex_shortExact (M : TauCeti.ComoduleCat.{u, u, u} R H) :
    (cofreeShortComplex R H M).ShortExact :=
  let U := forget₂ (TauCeti.ComoduleCat.{u, u, u} R H) (ModuleCat.{u} R)
  let η := (TauCeti.ComoduleCat.cofreeAdjunction R H).unit
  have hη : Mono (η.app M) := U.mono_of_mono_map ((ModuleCat.mono_iff_injective _).2 (by
    change Function.Injective (η.app M).toLinearMap
    rw [TauCeti.ComoduleCat.cofreeAdjunction_unit_app_toLinearMap]
    exact TauCeti.Comodule.coact_injective))
  { exact := ShortComplex.exact_cokernel (η.app M), mono_f := hη, epi_g := inferInstance }

private noncomputable def cofreeShortComplexMap {M N : TauCeti.ComoduleCat.{u, u, u} R H}
    (f : M ⟶ N) : cofreeShortComplex R H M ⟶ cofreeShortComplex R H N :=
  let G := TauCeti.ComoduleCat.cofreeFunctor R H
  let U := forget₂ (TauCeti.ComoduleCat.{u, u, u} R H) (ModuleCat.{u} R)
  let η := (TauCeti.ComoduleCat.cofreeAdjunction R H).unit
  { τ₁ := f
    τ₂ := G.map (U.map f)
    τ₃ := Limits.cokernel.desc (η.app M) (G.map (U.map f) ≫ Limits.cokernel.π (η.app N)) (by
      change (η.app M ≫ (U ⋙ G).map f) ≫ Limits.cokernel.π (η.app N) = 0
      rw [← η.naturality f, Category.assoc, Limits.cokernel.condition, Limits.comp_zero])
    comm₁₂ := by
      change (𝟭 (TauCeti.ComoduleCat.{u, u, u} R H)).map f ≫ η.app N = η.app M ≫ (U ⋙ G).map f
      exact η.naturality f
    comm₂₃ := (Limits.cokernel.π_desc _ _ _).symm }

private noncomputable def hochschildIsoRec :
    (n : ℕ) → (fixedFunctor R H).rightDerived n ≅
      TauCeti.Comodule.Cohomology.cohomologyFunctor R H n
  | 0 =>
    (fixedFunctor R H).rightDerivedZeroIsoSelf ≪≫ NatIso.ofComponents
      (fun M ↦ (TauCeti.Comodule.Cohomology.cohomologyZeroIso R H M).symm)
      (fun {M N} f ↦ by
        change ModuleCat.ofHom f.fixedMap ≫
            (TauCeti.Comodule.Cohomology.cohomologyZeroIso R H N).inv =
          (TauCeti.Comodule.Cohomology.cohomologyZeroIso R H M).inv ≫
            HomologicalComplex.homologyMap (TauCeti.Comodule.Cohomology.cochainComplexMap f) 0
        rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
        exact (TauCeti.Comodule.Cohomology.homologyMap_comp_cohomologyZeroIso_hom f).symm)
  | 1 => by
    let F := fixedFunctor R H
    let Hcoh := TauCeti.Comodule.Cohomology.cohomologyFunctor R H
    let U := forget₂ (TauCeti.ComoduleCat.{u, u, u} R H) (ModuleCat.{u} R)
    let S := cofreeShortComplex R H
    let hS := cofreeShortComplex_shortExact R H
    let e0 := hochschildIsoRec 0
    let δR (M) : (F.rightDerived 0).obj (S M).X₃ ⟶ (F.rightDerived 1).obj M :=
      rightDerivedδ F (hS M) 0
    let δH (M) : (Hcoh 0).obj (S M).X₃ ⟶ (Hcoh 1).obj M :=
      TauCeti.Comodule.Cohomology.δ (hS M) 0 1 rfl
    have hδR_ex (M) := rightDerivedδ_exact F (hS M) 0
    have hEpiR (M) : Epi (δR M) :=
      (ShortComplex.exact_iff_epi _
        ((isZero_rightDerived_fixedFunctor_cofree_succ R H (U.obj M) 0).eq_of_tgt _ _)).1
        (hδR_ex M).2.2.2
    have hEpiH (M) : Epi (δH M) :=
      TauCeti.Comodule.Cohomology.epi_δ_of_isZero (hS M) 0
        (isZero_cohomology_cofree_succ R H (U.obj M) 0)
    have hEpiH' (M) : Epi (TauCeti.Comodule.Cohomology.mapShortComplex₃ (hS M) rfl).g := hEpiH M
    let hom (M) : (F.rightDerived 1).obj M ⟶ (Hcoh 1).obj M :=
      (hδR_ex M).2.2.1.desc (e0.hom.app (S M).X₃ ≫ δH M) (by
        change ((F.rightDerived 0).map (S M).g) ≫ e0.hom.app (S M).X₃ ≫ δH M = 0
        rw [← Category.assoc, e0.hom.naturality, Category.assoc]
        erw [(TauCeti.Comodule.Cohomology.mapShortComplex₃ (hS M) rfl).zero]
        exact Limits.comp_zero)
    let inv (M) : (Hcoh 1).obj M ⟶ (F.rightDerived 1).obj M :=
      (TauCeti.Comodule.Cohomology.mapShortComplex₃_exact (hS M) rfl).desc
        (e0.inv.app (S M).X₃ ≫ δR M) (by
          change ((Hcoh 0).map (S M).g) ≫ e0.inv.app (S M).X₃ ≫ δR M = 0
          rw [← Category.assoc, e0.inv.naturality, Category.assoc, (hδR_ex M).1,
            Limits.comp_zero])
    exact NatIso.ofComponents
      (fun M ↦
        { hom := hom M, inv := inv M
          hom_inv_id := by
            rw [← cancel_epi (δR M), ← Category.assoc]
            dsimp [hom, inv]
            erw [(hδR_ex M).2.2.1.g_desc, Category.assoc,
              (TauCeti.Comodule.Cohomology.mapShortComplex₃_exact (hS M) rfl).g_desc]
            simp only [← Category.assoc, Iso.hom_inv_id_app]
            exact (Category.comp_id _).symm
          inv_hom_id := by
            rw [← cancel_epi (δH M), ← Category.assoc]
            dsimp [hom, inv]
            erw [(TauCeti.Comodule.Cohomology.mapShortComplex₃_exact (hS M) rfl).g_desc,
              Category.assoc, (hδR_ex M).2.2.1.g_desc]
            simp only [← Category.assoc, Iso.inv_hom_id_app]
            exact (Category.comp_id _).symm })
      (fun {M N} f ↦ by
        rw [← cancel_epi (δR M), ← Category.assoc]
        have hnat := rightDerivedδ_naturality F (hS M) (hS N) (cofreeShortComplexMap R H f) 0
        dsimp [cofreeShortComplexMap] at hnat
        erw [hnat]
        dsimp [hom]
        rw [Category.assoc, ← Category.assoc (δR M)]
        erw [(hδR_ex N).2.2.1.g_desc, (hδR_ex M).2.2.1.g_desc]
        rw [Category.assoc]
        have hδH := TauCeti.Comodule.Cohomology.δ_naturality (hS M) (hS N)
          (cofreeShortComplexMap R H f) 0 1 rfl
        dsimp [cofreeShortComplexMap] at hδH
        erw [e0.hom.naturality_assoc]
        exact congrArg ((e0.app (S M).X₃).hom ≫ ·) hδH.symm)
  | n + 2 => by
    let F := fixedFunctor R H
    let Hcoh := TauCeti.Comodule.Cohomology.cohomologyFunctor R H
    let U := forget₂ (TauCeti.ComoduleCat.{u, u, u} R H) (ModuleCat.{u} R)
    let S := cofreeShortComplex R H
    let hS := cofreeShortComplex_shortExact R H
    let ePrev := hochschildIsoRec (n + 1)
    let δR (M) : (F.rightDerived (n + 1)).obj (S M).X₃ ⟶ (F.rightDerived (n + 2)).obj M :=
      rightDerivedδ F (hS M) (n + 1)
    let δH (M) : (Hcoh (n + 1)).obj (S M).X₃ ⟶ (Hcoh (n + 2)).obj M :=
      TauCeti.Comodule.Cohomology.δ (hS M) (n + 1) (n + 2) rfl
    have hIsoR (M) : IsIso (δR M) := by
      have hδ := rightDerivedδ_exact F (hS M) (n + 1)
      have h1 : (F.rightDerived (n + 1)).map (S M).g = 0 :=
        (isZero_rightDerived_fixedFunctor_cofree_succ R H (U.obj M) n).eq_of_src _ _
      have h2 : (F.rightDerived (n + 2)).map (S M).f = 0 :=
        (isZero_rightDerived_fixedFunctor_cofree_succ R H (U.obj M) (n + 1)).eq_of_tgt _ _
      have : Mono (δR M) := (ShortComplex.exact_iff_mono _ h1).1 hδ.2.2.1
      have : Epi (δR M) := (ShortComplex.exact_iff_epi _ h2).1 hδ.2.2.2
      exact isIso_of_mono_of_epi _
    have hIsoH (M) : IsIso (δH M) :=
      TauCeti.Comodule.Cohomology.isIso_δ_of_isZero (hS M) (n + 1)
        (isZero_cohomology_cofree_succ R H (U.obj M) n)
        (isZero_cohomology_cofree_succ R H (U.obj M) (n + 1))
    exact NatIso.ofComponents
      (fun M ↦
        have := hIsoR M; have := hIsoH M
        (asIso (δR M)).symm ≪≫ ePrev.app (S M).X₃ ≪≫ asIso (δH M))
      (fun {M N} f ↦ by
        have := hIsoR M; have := hIsoH M; have := hIsoR N; have := hIsoH N
        rw [← cancel_epi (δR M), ← Category.assoc]
        have hnat := rightDerivedδ_naturality F (hS M) (hS N) (cofreeShortComplexMap R H f) (n + 1)
        dsimp [cofreeShortComplexMap] at hnat
        erw [hnat]
        simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Category.assoc,
          IsIso.hom_inv_id_assoc]
        erw [IsIso.hom_inv_id_assoc]
        have hδH := TauCeti.Comodule.Cohomology.δ_naturality (hS M) (hS N)
          (cofreeShortComplexMap R H f) (n + 1) (n + 2) rfl
        dsimp [cofreeShortComplexMap] at hδH
        erw [ePrev.hom.naturality_assoc]
        exact congrArg ((ePrev.app (S M).X₃).hom ≫ ·) hδH.symm)

/-- **Hochschild-to-right-derived comparison** (Jantzen I.4.14–4.16): for any flat bialgebra `H`
over `R`, the right derived functors `(fixedFunctor R H).rightDerived n` are naturally isomorphic
to TauCeti's Hochschild cohomology functors `cohomologyFunctor R H n`, compatibly with
`cohomologyZeroIso` in degree zero. -/
theorem exists_hochschildIsoRightDerived :
    ∃ e : ∀ n : ℕ, (fixedFunctor R H).rightDerived n ≅
        TauCeti.Comodule.Cohomology.cohomologyFunctor R H n,
      ∀ M, (fixedFunctor R H).rightDerivedZeroIsoSelf.inv.app M ≫ (e 0).hom.app M ≫
        (TauCeti.Comodule.Cohomology.cohomologyZeroIso R H M).hom = 𝟙 _ := by
  refine ⟨hochschildIsoRec R H, fun M ↦ ?_⟩
  change (fixedFunctor R H).rightDerivedZeroIsoSelf.inv.app M ≫
    ((fixedFunctor R H).rightDerivedZeroIsoSelf.hom.app M ≫
      (TauCeti.Comodule.Cohomology.cohomologyZeroIso R H M).inv) ≫
    (TauCeti.Comodule.Cohomology.cohomologyZeroIso R H M).hom = 𝟙 _
  erw [Category.assoc _ _ (TauCeti.Comodule.Cohomology.cohomologyZeroIso R H M).hom,
    Iso.inv_hom_id, Category.comp_id]
  exact (fixedFunctor R H).rightDerivedZeroIsoSelf.inv_hom_id_app M

end Comparison

end RationalGL2
