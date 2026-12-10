module

public import Lib.BrumerStark.DyadicRW.ConeExactIncl
import Lib.Adelic.Adeles.Basic
import Mathlib.Tactic.Lemma

/-!
# Fundamental Short Exact Sequence and Finiteness for `DyadicCone` (DKSW Lemma 4.5)

Proves that

```text
0 → Cl_S^T(H) → DyadicCone F H S T C → X_{H, S} → 0
```

is a short exact sequence of finitely generated `ℤ[Gal(H/F)]`-modules
(Dasgupta–Kakde–Silliman–Wang, Thm 2.1(1) and Lemma 4.5).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open Lib.BrumerStark.RitterWeiss
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra AdeleGaloisAction

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace Lib.BrumerStark.DyadicRW

section ExactSequence

open scoped Pointwise

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H] [IsGalois F H]

private lemma sumCoords_conePlaceMap (S : Finset (HeightOneSpectrum (𝓞 F)))
    (C : DyadicPlaceChoice F H) (b : S → MonoidAlgebra ℤ (GalG F H)) :
    (MonoidAlgebra.basis (PlacesAbove F H ∅ S) ℤ).sumCoords
        ((Representation.ofMulAction ℤ (GalG F H) (PlacesAbove F H ∅ S)).asModuleEquiv (conePlaceMap F H S C b)) =
      (MonoidAlgebra.basis (GalG F H) ℤ).sumCoords (∑ v : S, b v) := by
  have hsum_single (r : MonoidAlgebra ℤ (GalG F H)) (p : PlacesAbove F H ∅ S) :
      (MonoidAlgebra.basis (PlacesAbove F H ∅ S) ℤ).sumCoords
        ((Representation.ofMulAction ℤ (GalG F H) (PlacesAbove F H ∅ S)).asModuleEquiv
          (r • (Representation.ofMulAction ℤ (GalG F H) (PlacesAbove F H ∅ S)).asModuleEquiv.symm (MonoidAlgebra.single p (1 : ℤ)))) =
        (MonoidAlgebra.basis (GalG F H) ℤ).sumCoords r := by
    rw [Representation.asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply]
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp [map_add, ha, hb]
    | single g c =>
      rw [Representation.asAlgebraHom_single, LinearMap.smul_apply, map_smul,
        show MonoidAlgebra.single g c = c • MonoidAlgebra.single g (1 : ℤ) by ext; simp, map_smul]
      congr 1
      change (MonoidAlgebra.basis (PlacesAbove F H ∅ S) ℤ).sumCoords
        (Representation.ofMulAction ℤ (GalG F H) (PlacesAbove F H ∅ S) g (MonoidAlgebra.single p (1 : ℤ))) = _
      rw [Representation.ofMulAction_single]; simp
  simp only [conePlaceMap, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
  exact Finset.sum_congr rfl fun v _ ↦ hsum_single (b v) _

/-- `coneProj` is surjective (DKSW Lemma 4.5, BS2 Lemma 2.1(2)). -/
theorem coneProj_surjective (S T : Finset (HeightOneSpectrum (𝓞 F))) (C : DyadicPlaceChoice F H) :
    Function.Surjective (coneProj F H S T C) := by
  classical
  intro x
  let x₀ := (TauCeti.augmentationSubrepresentation ℤ (GalG F H) (PlacesAbove F H ∅ S)).toRepresentation.asModuleEquiv x
  have hplace : ∀ y : MonoidAlgebra ℤ (PlacesAbove F H ∅ S), ∃ b : S → MonoidAlgebra ℤ (GalG F H),
      (Representation.ofMulAction ℤ (GalG F H) (PlacesAbove F H ∅ S)).asModuleEquiv (conePlaceMap F H S C b) = y := by
    intro y; induction y using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, by rw [map_zero, map_zero]⟩
    | add a b ha hb =>
      obtain ⟨ba, ha⟩ := ha; obtain ⟨bb, hb⟩ := hb
      exact ⟨ba + bb, by rw [map_add, map_add, ha, hb]⟩
    | single p k =>
      rcases p with ⟨w, hw⟩ | ⟨w, hw⟩
      · exact absurd hw (by simp [infPlacesAbove])
      · have hwS : w.under (𝓞 F) ∈ S := Finset.mem_coe.mp ((HeightOneSpectrum.mem_primesAbove_iff (𝓞 F) (𝓞 H) (S : Set _) w).mp hw)
        let v : S := ⟨w.under (𝓞 F), hwS⟩
        have hlo1 := (C.wFin v.1).2
        have hlo2 : w.asIdeal.LiesOver v.1.asIdeal := ⟨rfl⟩
        obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.1.asIdeal (C.wFin v.1).1.asIdeal w.asIdeal (GalG F H)
        have hgp : g • chosenPlaceAbove F H S C v = Sum.inr ⟨w, hw⟩ :=
          congrArg Sum.inr (Subtype.ext <| HeightOneSpectrum.ext <| by rw [TauCeti.asIdeal_smul_primesAbove_ringOfIntegers]; exact hg)
        refine ⟨Pi.single v (MonoidAlgebra.single g k), ?_⟩
        simp only [conePlaceMap, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single v (fun v' _ hv' ↦ by rw [Pi.single_eq_of_ne hv', zero_smul]) (fun hv ↦ absurd (Finset.mem_univ v) hv),
          Pi.single_eq_same, Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single, LinearMap.smul_apply,
          LinearEquiv.apply_symm_apply]
        change k • Representation.ofMulAction ℤ (GalG F H) (PlacesAbove F H ∅ S) g (MonoidAlgebra.single (chosenPlaceAbove F H S C v) (1 : ℤ)) = _
        rw [Representation.ofMulAction_single, hgp]; ext q; simp [MonoidAlgebra.coeff_single]
  obtain ⟨b, hb⟩ := hplace x₀.1
  have haug_sum (r : MonoidAlgebra ℤ (GalG F H)) :
      MonoidAlgebra.augmentation ℤ (GalG F H) r = (MonoidAlgebra.basis (GalG F H) ℤ).sumCoords r := by
    induction r using MonoidAlgebra.induction_linear with | zero => simp | add _ _ ha hb => simp [map_add, ha, hb] | single _ _ => simp
  have hsum_b : (Rep.augmentation ℤ (GalG F H)).hom (- ∑ v : S, b v) = 0 := by
    have h0 := (TauCeti.mem_augmentationSubrepresentation_iff (k := ℤ) (G := GalG F H)).mp x₀.2
    rw [← hb, sumCoords_conePlaceMap] at h0
    rw [map_neg, neg_eq_zero, Rep.augmentation_hom_apply, haug_sum]; exact h0
  obtain ⟨a, ha⟩ := (TauCeti.AugmentationIdeal.exact_augmentationι_augmentation ℤ (GalG F H) _).1 hsum_b
  have hses := Rep.splittingModuleSES_shortExact (ideleClassRep F H) (globalFundamentalClass F H)
  rw [Rep.splittingModuleSES_def] at hses
  obtain ⟨y₀, hy₀⟩ := (Rep.epi_iff_surjective _).1 hses.epi_g a
  let y := (globalSplittingModule F H).ρ.asModuleEquiv.symm y₀
  have hy : splittingToGroupRing F H y = - ∑ v : S, b v := by
    rw [cex_splittingToGroupRing_apply, LinearEquiv.apply_symm_apply, hy₀, ha]
  refine ⟨(coneRelSubmodule F H S T C).mkQ ⟨(y, b), by rw [LinearMap.mem_ker]; exact (congrArg (· + ∑ v : S, b v) hy).trans (neg_add_cancel _)⟩, ?_⟩
  change coneKerToX F H S C _ = x
  apply (TauCeti.augmentationSubrepresentation ℤ (GalG F H) (PlacesAbove F H ∅ S)).toRepresentation.asModuleEquiv.injective
  apply Subtype.ext; erw [LinearEquiv.apply_symm_apply]; exact hb

/-- Exactness of `Cl_S^T(H) → DyadicCone F H S T C → X_{H, S}` (DKSW Lemma 4.5, BS2 Lemma 2.1(2)). -/
theorem coneExact (S T : Finset (HeightOneSpectrum (𝓞 F))) (C : DyadicPlaceChoice F H) :
    Function.Exact (coneIncl F H S T C) (coneProj F H S T C) := by
  classical
  intro z_bar; constructor
  · intro hz
    obtain ⟨z, rfl⟩ := (coneRelSubmodule F H S T C).mkQ_surjective z_bar
    have hplace0 : (Representation.ofMulAction ℤ (GalG F H) (PlacesAbove F H ∅ S)).asModuleEquiv (conePlaceMap F H S C z.1.2) = 0 := by
      have hz' := congrArg (fun u ↦ ((TauCeti.augmentationSubrepresentation ℤ (GalG F H) (PlacesAbove F H ∅ S)).toRepresentation.asModuleEquiv u).1) hz
      change ((TauCeti.augmentationSubrepresentation ℤ (GalG F H) (PlacesAbove F H ∅ S)).toRepresentation.asModuleEquiv (coneKerToX F H S C z)).1 = _ at hz'
      dsimp only [coneKerToX, LinearMap.coe_mk, AddHom.coe_mk] at hz'
      erw [LinearEquiv.apply_symm_apply] at hz'
      exact hz'.trans Submodule.coe_zero
    have hmap : ∀ (r : MonoidAlgebra ℤ (GalG F H)) (p : PlacesAbove F H ∅ S),
        (Representation.ofMulAction ℤ (GalG F H) (PlacesAbove F H ∅ S)).asModuleEquiv
          (r • (Representation.ofMulAction ℤ (GalG F H) (PlacesAbove F H ∅ S)).asModuleEquiv.symm (MonoidAlgebra.single p (1 : ℤ))) =
        MonoidAlgebra.mapDomain (· • p) r := by
      intro r p; rw [Representation.asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply]
      induction r using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => rw [map_add, LinearMap.add_apply, MonoidAlgebra.mapDomain_add, ha, hb]
      | single g c =>
        rw [Representation.asAlgebraHom_single, LinearMap.smul_apply, MonoidAlgebra.mapDomain_single]
        change c • Representation.ofMulAction ℤ (GalG F H) (PlacesAbove F H ∅ S) g (MonoidAlgebra.single p (1 : ℤ)) = _
        rw [Representation.ofMulAction_single]; ext q; simp [MonoidAlgebra.coeff_single]
    simp only [conePlaceMap, LinearMap.coe_mk, AddHom.coe_mk, map_sum, hmap] at hplace0
    have haug_coset (v : S) (q : Quotient (QuotientGroup.leftRel (MulAction.stabilizer (GalG F H) (C.wFin v.1).1.asIdeal))) :
        ∑ d : MulAction.stabilizer (GalG F H) (C.wFin v.1).1.asIdeal, (z.1.2 v).coeff (q.out * d.1) = 0 := by
      have hc := congrArg (fun f : MonoidAlgebra ℤ (PlacesAbove F H ∅ S) ↦ f.coeff (q.out • chosenPlaceAbove F H S C v)) hplace0
      change (∑ x, MonoidAlgebra.mapDomain (fun g ↦ g • chosenPlaceAbove F H S C x) (z.1.2 x)).coeff (q.out • chosenPlaceAbove F H S C v) = 0 at hc
      rw [cex_monoidAlgebra_coeff_sum] at hc
      rw [Finset.sum_eq_single v (fun v' _ hv' ↦ by
        rw [cex_coeff_mapDomain_]
        exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨g, hg⟩ ↦
          hv' ((cex_chosenPlaceAbove_smul_eq_iff F H S C v' v g q.out).mp hg).1)
        (fun h ↦ absurd (Finset.mem_univ v) h)] at hc
      have hr : z.1.2 v = ∑ g : GalG F H, MonoidAlgebra.single g ((z.1.2 v).coeff g) := by
        ext g; simp [MonoidAlgebra.coeff_single]
      conv_lhs at hc => rw [hr, cex_monoidAlgebra_mapDomain_sum, cex_monoidAlgebra_coeff_sum]
      simp_rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.coeff_single, Finsupp.single_apply] at hc
      have hite : (∑ g : GalG F H, if g • chosenPlaceAbove F H S C v = q.out • chosenPlaceAbove F H S C v then (z.1.2 v).coeff g else 0) =
          ∑ d : MulAction.stabilizer (GalG F H) (C.wFin v.1).1.asIdeal, (z.1.2 v).coeff (q.out * d.1) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij
          (fun g hg ↦ ⟨q.out⁻¹ * g, (cex_chosenPlaceAbove_smul_eq_iff F H S C v v g q.out).mp (Finset.mem_filter.mp hg).2 |>.2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun g₁ _ g₂ _ h ↦ mul_left_cancel (congrArg Subtype.val h))
          (fun d _ ↦ ⟨q.out * d.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (cex_chosenPlaceAbove_smul_eq_iff F H S C v v (q.out * d.1) q.out).mpr ⟨rfl, by simp⟩⟩, by ext; simp⟩)
          (fun g _ ↦ by simp)
      exact hite.symm.trans hc
    have hlift (v : S) (q : Quotient (QuotientGroup.leftRel (MulAction.stabilizer (GalG F H) (C.wFin v.1).1.asIdeal))) :
        ∃ x : (letI := (C.wFin v.1).2; (localSplittingModule (F := F) (H := H) v.1 (C.wFin v.1).1).V),
          splittingToGroupRing F H ((globalSplittingModule F H).ρ.asModuleEquiv.symm ((C.ψ v.1).hom x)) =
            MonoidAlgebra.mapDomain (MulAction.stabilizer (GalG F H) (C.wFin v.1).1.asIdeal).subtype
              (∑ d : MulAction.stabilizer (GalG F H) (C.wFin v.1).1.asIdeal, MonoidAlgebra.single d ((z.1.2 v).coeff (q.out * d.1))) := by
      have hlo := (C.wFin v.1).2
      let D := MulAction.stabilizer (GalG F H) (C.wFin v.1).1.asIdeal
      let e := MulEquiv.ofBijective (HeightOneSpectrum.decompositionHom v.1 (C.wFin v.1).1)
        ⟨HeightOneSpectrum.decompositionHom_injective v.1 (C.wFin v.1).1, HeightOneSpectrum.decompositionHom_surjective v.1 (C.wFin v.1).1⟩
      let a : MonoidAlgebra ℤ D := ∑ d : D, MonoidAlgebra.single d ((z.1.2 v).coeff (q.out * d.1))
      have ha0 : (Rep.augmentation ℤ _).hom (MonoidAlgebra.mapDomain e.toMonoidHom a) = 0 := by
        rw [Rep.augmentation_hom_apply]
        have h1 : ∀ y : MonoidAlgebra ℤ D, MonoidAlgebra.augmentation ℤ _ (MonoidAlgebra.mapDomain e.toMonoidHom y) = MonoidAlgebra.augmentation ℤ D y := fun y ↦ by
          induction y using MonoidAlgebra.induction_linear with
          | zero => simp
          | add p' q' hp hq => simp only [MonoidAlgebra.mapDomain_add, map_add]; rw [hp, hq]
          | single g r => simp [MonoidAlgebra.mapDomain_single]
        rw [h1]; simp only [a, map_sum, MonoidAlgebra.augmentation_single]; exact haug_coset v q
      obtain ⟨b, hb⟩ := (TauCeti.AugmentationIdeal.exact_augmentationι_augmentation ℤ _ _).1 ha0
      have hses := Rep.splittingModuleSES_shortExact (localUnitsRep (F := F) (H := H) v.1 (C.wFin v.1).1) (localFundamentalClass (F := F) (H := H) v.1 (C.wFin v.1).1)
      rw [Rep.splittingModuleSES_def] at hses
      obtain ⟨x, hx⟩ := (Rep.epi_iff_surjective _).1 hses.epi_g b
      refine ⟨x, ?_⟩
      rw [cex_splittingToGroupRing_psi, hx, hb]
      congr 1
      rw [← cex_monoidAlgebra_mapDomain_comp]
      ext d₀
      rw [cex_coeff_mapDomain_]
      have hid : (⇑e.symm.toMonoidHom ∘ ⇑e.toMonoidHom) = id := funext fun d ↦ e.left_inv d
      rw [hid, Finsupp.mapDomain_id]
    choose x hx using hlift
    let R : coneKer F H S := ∑ v : S, ∑ q, MonoidAlgebra.single q.out (1 : ℤ) • localRelElem F H S C v (x v q)
    have hR : R ∈ coneRelSubmodule F H S T C :=
      Submodule.sum_mem _ fun v _ ↦ Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨v, x v q, rfl⟩))
    have hsnd : (z + R).1.2 = 0 := by
      ext v g
      have hvR : R.1.2 v = - z.1.2 v := by
        have hsumR : R.1.2 v = ∑ v' : S, ∑ q, MonoidAlgebra.single q.out (1 : ℤ) * (localRelElem F H S C v' (x v' q)).1.2 v := by
          simp [R, Prod.snd_sum]
        rw [hsumR]
        rw [Finset.sum_eq_single v (fun v' _ hv' ↦ Finset.sum_eq_zero fun q _ ↦ by simp [localRelElem, hv']) (fun hv ↦ absurd (Finset.mem_univ v) hv)]
        simp only [localRelElem, Pi.neg_apply, Pi.single_eq_same, mul_neg, Finset.sum_neg_distrib]
        congr 1
        have hq_sum (q : Quotient (QuotientGroup.leftRel (MulAction.stabilizer (GalG F H) (C.wFin v.1).1.asIdeal))) :
            MonoidAlgebra.single q.out (1 : ℤ) * splittingToGroupRing F H ((globalSplittingModule F H).ρ.asModuleEquiv.symm ((C.ψ v.1).hom (x v q))) =
              ∑ d : MulAction.stabilizer (GalG F H) (C.wFin v.1).1.asIdeal, MonoidAlgebra.single (q.out * d.1) ((z.1.2 v).coeff (q.out * d.1)) := by
          rw [hx v q, cex_single_one_mul_mapDomain, cex_monoidAlgebra_mapDomain_sum]
          simp only [MonoidAlgebra.mapDomain_single]
        simp_rw [hq_sum]
        let D := MulAction.stabilizer (GalG F H) (C.wFin v.1).1.asIdeal
        let e : Quotient (QuotientGroup.leftRel D) × D ≃ GalG F H :=
          { toFun := fun p ↦ p.1.out * p.2.1
            invFun := fun g ↦ ⟨Quotient.mk _ g, ⟨(Quotient.mk (QuotientGroup.leftRel D) g).out⁻¹ * g,
              QuotientGroup.leftRel_apply.mp (Quotient.exact (Quotient.out_eq _))⟩⟩
            left_inv := fun ⟨q, d⟩ ↦ by
              have hq : Quotient.mk (QuotientGroup.leftRel D) (q.out * d.1) = q :=
                (Quotient.sound (QuotientGroup.leftRel_apply.mpr (by simp))).trans (Quotient.out_eq q)
              ext; exact hq; simp [hq]
            right_inv := fun g ↦ by simp }
        rw [← Fintype.sum_prod_type']
        change ∑ p : Quotient (QuotientGroup.leftRel D) × D, MonoidAlgebra.single (e p) ((z.1.2 v).coeff (e p)) = z.1.2 v
        rw [Fintype.sum_equiv e _ (fun g ↦ MonoidAlgebra.single g ((z.1.2 v).coeff g)) (fun _ ↦ rfl)]
        ext g'; simp [MonoidAlgebra.coeff_single]
      simp [hvR]
    have hsplit0 : splittingToGroupRing F H (z + R).1.1 = 0 := by
      have hker := (z + R).2; rw [LinearMap.mem_ker] at hker
      change splittingToGroupRing F H (z + R).1.1 + ∑ v : S, (z + R).1.2 v = 0 at hker
      rw [hsnd] at hker; simpa using hker
    have hproj0 : (Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H)).hom ((globalSplittingModule F H).ρ.asModuleEquiv (z + R).1.1) = 0 := by
      rw [cex_splittingToGroupRing_apply] at hsplit0
      exact TauCeti.AugmentationIdeal.augmentationι_injective ℤ (GalG F H) (hsplit0.trans (map_zero _).symm)
    have hses := Rep.splittingModuleSES_shortExact (ideleClassRep F H) (globalFundamentalClass F H)
    rw [Rep.splittingModuleSES_def] at hses
    obtain ⟨c₀, hc₀⟩ := ((Rep.exact_iff_function_exact _).1 hses.exact _).1 hproj0
    let c := (ideleClassRep F H).ρ.asModuleEquiv.symm c₀
    refine ⟨ideleClassToRayClassSLinear F H S T c, ?_⟩
    rw [cex_coneIncl_apply_ideleClass]
    have hceq : ideleClassToConeKer F H S c = z + R := by
      apply Subtype.ext; apply Prod.ext
      · apply (globalSplittingModule F H).ρ.asModuleEquiv.injective
        change (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)).hom ((ideleClassRep F H).ρ.asModuleEquiv c) = _
        rw [LinearEquiv.apply_symm_apply]; exact hc₀
      · exact hsnd.symm
    rw [hceq, Submodule.mkQ_apply, Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero _).mpr hR, add_zero]; rfl
  · rintro ⟨r, rfl⟩
    obtain ⟨c, rfl⟩ := ideleClassToRayClassSLinear_surjective F H S T r
    rw [cex_coneIncl_apply_ideleClass]
    change coneKerToX F H S C (ideleClassToConeKer F H S c) = 0
    apply (TauCeti.augmentationSubrepresentation ℤ (GalG F H) (PlacesAbove F H ∅ S)).toRepresentation.asModuleEquiv.injective
    apply Subtype.ext; rw [map_zero, Submodule.coe_zero]; erw [LinearEquiv.apply_symm_apply]
    change (Representation.ofMulAction ℤ (GalG F H) (PlacesAbove F H ∅ S)).asModuleEquiv
      (conePlaceMap F H S C (ideleClassToConeKer F H S c).1.2) = 0
    have h0 : (ideleClassToConeKer F H S c).1.2 = 0 := rfl
    rw [h0, map_zero, map_zero]

/-- `DyadicCone F H S T C` is finitely generated over `ℤ[G]` (as an extension of f.g. `X_{H, S}`
by finite `Cl_S^T(H)`). -/
theorem moduleFinite_dyadicCone (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (C : DyadicPlaceChoice F H) :
    Module.Finite (MonoidAlgebra ℤ (GalG F H)) (DyadicCone F H S T C) := by
  have hfin_ray : Finite (rayClassSModule F H S T) := by
    have : Finite (RayClassGroup (smoothingModulusT F H T)) := inferInstance
    have : Finite (RayClassGroupS F H S T) := Quotient.finite _
    exact Finite.of_equiv _ (rayClassSRep F H S T).asModuleEquiv.toEquiv.symm
  let _ : Fintype (rayClassSModule F H S T) := Fintype.ofFinite _
  have : Module.Finite ℤ (rayClassSModule F H S T) :=
    ⟨⟨Finset.univ, by rw [Finset.coe_univ, Submodule.span_univ]⟩⟩
  have : Module.Finite (MonoidAlgebra ℤ (GalG F H)) (rayClassSModule F H S T) :=
    Module.Finite.of_restrictScalars_finite ℤ _ _
  have hfin_places : Finite (PlacesAbove F H ∅ S) := by
    have : IsEmpty ↥(infPlacesAbove F H ∅) := ⟨fun ⟨_, hw⟩ ↦ by simp [infPlacesAbove] at hw⟩
    have : Finite ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H) (S : Set _)) :=
      (HeightOneSpectrum.primesAbove_finite (𝓞 F) (𝓞 H) (Set.toFinite _)).to_subtype
    infer_instance
  let _ : Fintype (PlacesAbove F H ∅ S) := Fintype.ofFinite _
  have : Module.Finite ℤ (MonoidAlgebra ℤ (PlacesAbove F H ∅ S)) := inferInstance
  have : Module.Finite ℤ (TauCeti.augmentationSubrepresentation ℤ (GalG F H) (PlacesAbove F H ∅ S)).toSubmodule := inferInstance
  have : Module.Finite ℤ (degreeZeroPlacesModule F H ∅ S) :=
    Module.Finite.equiv (TauCeti.augmentationSubrepresentation ℤ (GalG F H) (PlacesAbove F H ∅ S)).toRepresentation.asModuleEquiv.symm
  have : Module.Finite (MonoidAlgebra ℤ (GalG F H)) (degreeZeroPlacesModule F H ∅ S) :=
    Module.Finite.of_restrictScalars_finite ℤ _ _
  let K := LinearMap.ker (coneProj F H S T C)
  have hK : K = LinearMap.range (coneIncl F H S T C) := by ext x; exact (coneExact F H S T C x)
  have : Module.Finite (MonoidAlgebra ℤ (GalG F H)) K := hK ▸ inferInstance
  have : Module.Finite (MonoidAlgebra ℤ (GalG F H)) (DyadicCone F H S T C ⧸ K) :=
    Module.Finite.equiv ((coneProj F H S T C).quotKerEquivOfSurjective (coneProj_surjective F H S T C)).symm
  exact Module.Finite.of_submodule_quotient K

end ExactSequence

end Lib.BrumerStark.DyadicRW
