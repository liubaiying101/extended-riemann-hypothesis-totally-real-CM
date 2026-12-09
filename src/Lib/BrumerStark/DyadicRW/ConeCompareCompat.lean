module

public import Lib.BrumerStark.DyadicRW.ConeCompareEmbed
public import Lib.BrumerStark.DyadicRW.ConeCompareX
public import Lib.BrumerStark.DyadicRW.ConeExactIncl

/-!
# Compatibility of `coneToNabla` with the `Cl` and `X` Maps

* `coneToNabla_coneIncl`: `coneToNabla ∘ coneIncl = clToNabla` (via the snake compatibility of
  `RichDiagram`).
* `nablaToX_coneToNabla`: `nablaToX ∘ coneToNabla = degZeroIncl ∘ coneProj` (via `bToX_comm`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open Lib.BrumerStark.RitterWeiss
open scoped NumberField MonoidAlgebra

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace Lib.BrumerStark.DyadicRW

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H] [IsGalois F H]

variable {S T : Finset (HeightOneSpectrum (𝓞 F))} {C : DyadicPlaceChoice F H}
  (rd : RichDiagram F H S T C)

theorem coneIncl_ideleClass (c : (ideleClassRep F H).ρ.asModule) :
    coneIncl F H S T C (ideleClassToRayClassSLinear F H S T c) =
      Submodule.Quotient.mk (ideleClassToConeKer F H S c) := by
  have hq : ((ideleClassToRayClassSLinear F H S T).quotKerEquivOfSurjective
      (ideleClassToRayClassSLinear_surjective F H S T)).symm (ideleClassToRayClassSLinear F H S T c) =
      Submodule.Quotient.mk c := by rw [LinearEquiv.symm_apply_eq]; rfl
  simp only [coneIncl, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hq,
    Submodule.liftQ_apply]
  rfl

theorem coneToNabla_coneIncl (c : rayClassSModule F H S T) :
    coneToNabla rd (coneIncl F H S T C c) = repHomAsLinear rd.rw.clToNabla c := by
  obtain ⟨c₀, rfl⟩ := ideleClassToRayClassSLinear_surjective F H S T c
  rw [coneIncl_ideleClass, coneToNabla_mk]
  have := rd.top.epi_θ
  let incl := Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)
  obtain ⟨x, hx⟩ := repHomAsLinear_surjective rd.θ (repHomAsLinear incl c₀)
  have hamb : liftAmbient rd (x, 0) = (ideleClassToConeKer F H S c₀).1 := Prod.ext hx rfl
  have hp : (x, (0 : S → MonoidAlgebra ℤ (GalG F H))) ∈ liftDom rd := by
    change liftAmbient rd _ ∈ coneKer F H S; rw [hamb]; exact Submodule.coe_mem _
  have hz : liftToCone rd ⟨_, hp⟩ = ideleClassToConeKer F H S c₀ := Subtype.ext hamb
  rw [← hz, coneKerToNabla_liftToCone]
  let θW := smoothθW F H S rd.top.S' rd.top.wInf C.wFin
  have hθW : repHomAsLinear rd.vToW x ∈ LinearMap.ker (repHomAsLinear θW) := by
    rw [LinearMap.mem_ker, ← repHomAsLinear_comp_apply, rd.top.comm_W, repHomAsLinear_comp_apply,
      hx, ← repHomAsLinear_comp_apply, Rep.splittingModuleIncl_comp_splittingModuleProj]; rfl
  obtain ⟨w', hw'⟩ := (kerAsModuleEquiv θW).surjective ⟨_, hθW⟩
  have hw'' : repHomAsLinear (kernel.ι θW) w' = repHomAsLinear rd.vToW x := congrArg Subtype.val hw'
  rw [liftToNabla_eq rd _ (repHomAsLinear (rd.wθIso.inv ≫ rd.wθToBθ ≫ rd.bθIso.hom) w')]
  · rw [← repHomAsLinear_comp_apply, ← repHomAsLinear_comp_apply]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    have hs := rd.snake_comm (rd.wθIso.inv.hom ((kernel θW).ρ.asModuleEquiv w'))
      (rd.V.ρ.asModuleEquiv x) ((ideleClassRep F H).ρ.asModuleEquiv c₀)
      (by
        have h1 : (kernel.ι θW).hom (rd.wθIso.hom.hom (rd.wθIso.inv.hom
            ((kernel θW).ρ.asModuleEquiv w'))) = (kernel.ι θW).hom ((kernel θW).ρ.asModuleEquiv w') := by
          rw [← rep_hom_comp_apply rd.wθIso.inv, Iso.inv_hom_id]; rfl
        rw [h1]; exact hw''.symm)
      hx.symm
    exact hs.symm
  · simp only [liftToB, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.snd_apply,
      LinearMap.fst_apply, map_zero, zero_add]
    rw [← repHomAsLinear_comp_apply]
    simp only [Category.assoc]
    rw [rd.wToB_comm, repHomAsLinear_comp_apply, hw'', ← repHomAsLinear_comp_apply]

omit [NumberField F] [NumberField H] [IsGalois F H] in
theorem mapDomain_comp' {X Y Z : Type} (g : Y → Z) (f : X → Y) (x : MonoidAlgebra ℤ X) :
    MonoidAlgebra.mapDomain (g ∘ f) x = MonoidAlgebra.mapDomain g (MonoidAlgebra.mapDomain f x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp only [MonoidAlgebra.mapDomain_zero]
  | add a b ha hb => simp only [MonoidAlgebra.mapDomain_add, ha, hb]
  | single p c => simp only [MonoidAlgebra.mapDomain_single, Function.comp_apply]

omit [NumberField F] [NumberField H] [IsGalois F H] in
theorem ofMulAction_smul_single_coe {X : Type} [MulAction (GalG F H) X]
    (r : MonoidAlgebra ℤ (GalG F H)) (p : X) :
    (Representation.ofMulAction ℤ (GalG F H) X).asModuleEquiv
        (r • (Representation.ofMulAction ℤ (GalG F H) X).asModuleEquiv.symm
          (MonoidAlgebra.single p (1 : ℤ))) =
      MonoidAlgebra.mapDomain (· • p) r := by
  rw [Representation.asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply]
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, LinearMap.add_apply, ha, hb, MonoidAlgebra.mapDomain_add]
  | single g c =>
    rw [Representation.asAlgebraHom_single, LinearMap.smul_apply,
      Representation.ofMulAction_single, MonoidAlgebra.mapDomain_single]
    exact (single_eq_smul_single _ c).symm

theorem conePlaceMap_coe (b : S → MonoidAlgebra ℤ (GalG F H)) :
    (Representation.ofMulAction ℤ (GalG F H) (PlacesAbove F H ∅ S)).asModuleEquiv
        (conePlaceMap F H S C b) =
      ∑ v, MonoidAlgebra.mapDomain (· • chosenPlaceAbove F H S C v) (b v) := by
  simp only [conePlaceMap, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
  exact Finset.sum_congr rfl fun v _ ↦ ofMulAction_smul_single_coe _ _

open Classical in
theorem bToY_coneSToB_single {S' : Finset (HeightOneSpectrum (𝓞 F))} {hSS' : S ⊆ S'}
    {wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v}
    {wFin : ∀ v : HeightOneSpectrum (𝓞 F),
      { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal }}
    (bot : RichBottomData F H S S' hSS' wInf wFin) (v : S) (r : MonoidAlgebra ℤ (GalG F H)) :
    bot.bToY.hom ((smoothB F H S').ρ.asModuleEquiv (coneSToB F H S S' (Pi.single v r))) =
      MonoidAlgebra.mapDomain (· • (Sum.inr (wFinAbove F H S wFin v) :
        PlacesAbove F H Finset.univ S)) r := by
  classical
  have e1 := bot.bToY_inr_single v _ (coneSToB_single_self F H S S' hSS' v (MonoidAlgebra.single 1 1))
    (coneSToB_single_ne F H S S' hSS' v _)
  have hs : Pi.single v r = r • Pi.single v (MonoidAlgebra.single (1 : GalG F H) (1 : ℤ)) := by
    funext v'
    by_cases h : v' = v
    · subst h; simp [← MonoidAlgebra.one_def]
    · simp [h]
  rw [hs, map_smul, Representation.asModuleEquiv_map_smul]
  clear hs
  generalize (smoothB F H S').ρ.asModuleEquiv
    (coneSToB F H S S' (Pi.single v (MonoidAlgebra.single 1 1))) = e at e1 ⊢
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, LinearMap.add_apply, map_add, ha, hb, MonoidAlgebra.mapDomain_add]
  | single g c =>
    rw [Representation.asAlgebraHom_single, LinearMap.smul_apply, map_zsmul, Rep.hom_comm_apply,
      e1, MonoidAlgebra.mapDomain_single]
    change c • Representation.ofMulAction ℤ (GalG F H) _ g _ = _
    rw [Representation.ofMulAction_single]
    exact (single_eq_smul_single _ c).symm

theorem bToY_coneSToB {S' : Finset (HeightOneSpectrum (𝓞 F))} {hSS' : S ⊆ S'}
    {wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v}
    {wFin : ∀ v : HeightOneSpectrum (𝓞 F),
      { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal }}
    (bot : RichBottomData F H S S' hSS' wInf wFin) (b : S → MonoidAlgebra ℤ (GalG F H)) :
    bot.bToY.hom ((smoothB F H S').ρ.asModuleEquiv (coneSToB F H S S' b)) =
      ∑ v, MonoidAlgebra.mapDomain (· • (Sum.inr (wFinAbove F H S wFin v) :
        PlacesAbove F H Finset.univ S)) (b v) := by
  classical
  conv_lhs => rw [← Finset.univ_sum_single b, map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun v _ ↦ bToY_coneSToB_single bot v (b v)

theorem nablaToX_coneToNabla (z : DyadicCone F H S T C) :
    repHomAsLinear rd.rw.nablaToX (coneToNabla rd z) = degZeroIncl F H S (coneProj F H S T C z) := by
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ z
  obtain ⟨p, rfl⟩ := liftToCone_surjective rd z
  rw [Submodule.mkQ_apply, coneToNabla_mk, coneKerToNabla_liftToCone]
  set k := (kerAsModuleEquiv rd.bot.θB).symm ⟨liftToB rd p.1, liftToB_mem_ker rd p⟩ with hk_def
  have hk : repHomAsLinear (kernel.ι rd.bot.θB) k = liftToB rd p.1 :=
    congrArg Subtype.val ((kerAsModuleEquiv rd.bot.θB).apply_symm_apply _)
  rw [liftToNabla_eq rd p k hk]
  apply (TauCeti.augmentationSubrepresentation ℤ (GalG F H)
    (PlacesAbove F H Finset.univ S)).toRepresentation.asModuleEquiv.injective
  apply Subtype.ext
  rw [degZeroIncl_coe]
  have hc := congrArg (fun f ↦ f.hom ((kernel rd.bot.θB).ρ.asModuleEquiv k)) rd.bToX_comm
  have hiso := rd.bot.ker_θY_iso_apply (rd.bot.ker_θY_iso.inv.hom (rd.rw.nablaToX.hom
    (rd.rw.bToNabla.hom (rd.bθIso.inv.hom ((kernel rd.bot.θB).ρ.asModuleEquiv k)))))
  rw [← rep_hom_comp_apply rd.bot.ker_θY_iso.inv rd.bot.ker_θY_iso.hom, Iso.inv_hom_id] at hiso
  refine hiso.trans (hc.trans ?_)
  have hk' : (kernel.ι rd.bot.θB).hom ((kernel rd.bot.θB).ρ.asModuleEquiv k) =
      (smoothB F H rd.top.S').ρ.asModuleEquiv (liftToB rd p.1) := hk
  rw [rep_hom_comp_apply, hk']
  have hsplit : (smoothB F H rd.top.S').ρ.asModuleEquiv (liftToB rd p.1) =
      (smoothB F H rd.top.S').ρ.asModuleEquiv (coneSToB F H S rd.top.S' p.1.2) +
        (smoothB F H rd.top.S').ρ.asModuleEquiv (repHomAsLinear (rd.vToW ≫ rd.bot.γ) p.1.1) :=
    map_add _ _ _
  have h0 : rd.bot.bToY.hom ((smoothB F H rd.top.S').ρ.asModuleEquiv
      (repHomAsLinear (rd.vToW ≫ rd.bot.γ) p.1.1)) = 0 := by
    change (rd.vToW ≫ rd.bot.γ ≫ rd.bot.bToY).hom _ = 0
    rw [rd.bot.γ_comp_bToY, comp_zero]; rfl
  rw [hsplit, map_add, h0, add_zero, bToY_coneSToB]
  change _ = MonoidAlgebra.mapDomain (placesIncl F H S)
    ((Representation.ofMulAction ℤ (GalG F H) (PlacesAbove F H ∅ S)).asModuleEquiv
      (conePlaceMap F H S C p.1.2))
  rw [conePlaceMap_coe, ← placesInclLinear_apply, map_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [placesInclLinear_apply, ← mapDomain_comp']
  congr 1

end Lib.BrumerStark.DyadicRW
