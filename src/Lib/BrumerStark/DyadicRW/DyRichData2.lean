module

public import Lib.BrumerStark.DyadicRW.DyRichData1
import Lib.BrumerStark.DyadicRW.DyRichBottom2
import Lib.BrumerStark.DyadicRW.DyRichTop2
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma

/-!
# Enriched Ritter–Weiss Diagram Data, part 2 (port of `RitterWeiss.RichData`)

Existence of `RichDiagram F H S T C`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open Lib.BrumerStark.RitterWeiss
open scoped NumberField MonoidAlgebra AdicCompletionExtension Pointwise

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace Lib.BrumerStark.DyadicRW

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H] [IsGalois F H]

section Helpers

variable {F H}

private lemma richTopSnake (S T : Finset (HeightOneSpectrum (𝓞 F)))
    {V W : Rep ℤ (GalG F H)} (jToV : smoothIdelesRepAux F H S T ⟶ V) (vToW : V ⟶ W)
    (hjvw : jToV ≫ vToW = 0) (hSE_VW : (ShortComplex.mk jToV vToW hjvw).ShortExact)
    (θ : V ⟶ globalSplittingModule F H) (θW : W ⟶ augIdeal F H)
    (hcommJ : jToV ≫ θ = smoothIdelesToIdeleClassAux F H S T ≫
      Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H))
    (hcommW : vToW ≫ θW = θ ≫
      Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H))
    (hepiθ : Epi θ)
    (hzU : smoothSUnitsToSmoothIdelesAux F H S T ≫ smoothIdelesToIdeleClassAux F H S T = 0)
    (hExU : (ShortComplex.mk (smoothSUnitsToSmoothIdelesAux F H S T)
      (smoothIdelesToIdeleClassAux F H S T) hzU).Exact)
    (hzCl : smoothIdelesToIdeleClassAux F H S T ≫ dyr_ideleClassToRayClassS F H S T = 0)
    (hEpiCl : Epi (dyr_ideleClassToRayClassS F H S T))
    (hExCl : (ShortComplex.mk (smoothIdelesToIdeleClassAux F H S T)
      (dyr_ideleClassToRayClassS F H S T) hzCl).Exact) :
    let uToVθ : smoothSUnitsRep F H S T ⟶ kernel θ :=
      kernel.lift θ (smoothSUnitsToSmoothIdelesAux F H S T ≫ jToV)
        (by rw [Category.assoc, hcommJ, reassoc_of% hzU, zero_comp])
    let vθToWθ : kernel θ ⟶ kernel θW :=
      kernel.lift θW (kernel.ι θ ≫ vToW)
        (by rw [Category.assoc, hcommW, kernel.condition_assoc, zero_comp])
    ∃ (huv : uToVθ ≫ vθToWθ = 0) (δ : kernel θW ⟶ Rep.of (rayClassSRep F H S T))
      (hvδ : vθToWθ ≫ δ = 0),
      (ShortComplex.mk uToVθ vθToWθ huv).Exact ∧
      (ShortComplex.mk vθToWθ δ hvδ).Exact ∧
      Epi δ ∧
      ∀ (w : (kernel θW).V) (v : V.V) (c : (ideleClassRep F H).V),
        vToW.hom v = (kernel.ι θW).hom w →
        (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)).hom c = θ.hom v →
        δ.hom w = (dyr_ideleClassToRayClassS F H S T).hom c := by
  intro uToVθ vθToWθ
  let incl := Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)
  let proj := Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H)
  have hSpl : (ShortComplex.mk incl proj
      (Rep.splittingModuleIncl_comp_splittingModuleProj _ _)).ShortExact := by
    simpa [Rep.splittingModuleSES_def] using
      Rep.splittingModuleSES_shortExact (ideleClassRep F H) (globalFundamentalClass F H)
  have huv : uToVθ ≫ vθToWθ = 0 := by
    rw [← cancel_mono (kernel.ι θW), Category.assoc, kernel.lift_ι, ← Category.assoc,
      kernel.lift_ι, Category.assoc, hjvw, comp_zero, zero_comp]
  have hEx_VW := (Rep.exact_iff_function_exact _).1 hSE_VW.exact
  have hEx_Spl := (Rep.exact_iff_function_exact _).1 hSpl.exact
  have hInj_incl := (Rep.mono_iff_injective incl).1 hSpl.mono_f
  have hSurj_vToW := (Rep.epi_iff_surjective vToW).1 hSE_VW.epi_g
  have hδ_lift (w : (kernel θW).V) : ∃ (v : V.V) (c : (ideleClassRep F H).V),
      vToW.hom v = (kernel.ι θW).hom w ∧ incl.hom c = θ.hom v := by
    obtain ⟨v, hv⟩ := hSurj_vToW ((kernel.ι θW).hom w)
    obtain ⟨c, hc⟩ := (hEx_Spl _).1 (show proj.hom (θ.hom v) = 0 by
      change ((ideleClassRep F H).splittingModuleProj (globalFundamentalClass F H)).hom (θ.hom v) = 0
      rw [← dyr_rep_sq_apply hcommW v, hv]; exact dyr_rep_comp_zero (kernel.condition θW) w)
    exact ⟨v, c, hv, hc⟩
  have hδ_uniq {v₁ v₂ : V.V} {c₁ c₂ : (ideleClassRep F H).V}
      (hv : vToW.hom v₁ = vToW.hom v₂) (hc₁ : incl.hom c₁ = θ.hom v₁) (hc₂ : incl.hom c₂ = θ.hom v₂) :
      (dyr_ideleClassToRayClassS F H S T).hom c₁ = (dyr_ideleClassToRayClassS F H S T).hom c₂ := by
    obtain ⟨j, hj⟩ := (hEx_VW (v₁ - v₂)).1 (by rw [map_sub, hv, sub_self])
    have hc : c₁ - c₂ = (smoothIdelesToIdeleClassAux F H S T).hom j :=
      hInj_incl (by rw [map_sub, hc₁, hc₂, ← map_sub, ← hj]; exact dyr_rep_sq_apply hcommJ j)
    rw [← sub_eq_zero, ← map_sub, hc]; exact dyr_rep_comp_zero hzCl j
  let δfun (w : (kernel θW).V) : (Rep.of (rayClassSRep F H S T)).V :=
    (dyr_ideleClassToRayClassS F H S T).hom (hδ_lift w).choose_spec.choose
  have hδ_spec (w : (kernel θW).V) {v : V.V} {c : (ideleClassRep F H).V}
      (hv : vToW.hom v = (kernel.ι θW).hom w) (hc : incl.hom c = θ.hom v) :
      δfun w = (dyr_ideleClassToRayClassS F H S T).hom c :=
    hδ_uniq ((hδ_lift w).choose_spec.choose_spec.1.trans hv.symm)
      (hδ_lift w).choose_spec.choose_spec.2 hc
  let δadd : (kernel θW).V →+ (Rep.of (rayClassSRep F H S T)).V :=
    AddMonoidHom.mk' δfun fun w₁ w₂ ↦ by
      obtain ⟨v₁, c₁, hv₁, hc₁⟩ := hδ_lift w₁; obtain ⟨v₂, c₂, hv₂, hc₂⟩ := hδ_lift w₂
      rw [hδ_spec (w₁ + w₂) (v := v₁ + v₂) (c := c₁ + c₂) (by rw [map_add, hv₁, hv₂, map_add])
        (by rw [map_add, hc₁, hc₂, map_add]), map_add, hδ_spec w₁ hv₁ hc₁, hδ_spec w₂ hv₂ hc₂]
  let δ : kernel θW ⟶ Rep.of (rayClassSRep F H S T) :=
    Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
      { toFun := δfun, map_add' := δadd.map_add, map_smul' := fun n w ↦ by
          rw [RingHom.id_apply, dyr_module_int_smul_eq (kernel θW).hV2, ← zsmul_eq_smul]; exact δadd.map_zsmul n w }
      fun σ w ↦ by
        obtain ⟨v, c, hv, hc⟩ := hδ_lift w
        change δfun ((kernel θW).ρ σ w) = (Rep.of (rayClassSRep F H S T)).ρ σ (δfun w)
        rw [hδ_spec ((kernel θW).ρ σ w) (v := V.ρ σ v) (c := (ideleClassRep F H).ρ σ c)
          (by rw [Rep.hom_comm_apply vToW σ v, hv, ← Rep.hom_comm_apply (kernel.ι θW) σ w])
          (by rw [Rep.hom_comm_apply incl σ c, hc, ← Rep.hom_comm_apply θ σ v]),
          hδ_spec w hv hc, Rep.hom_comm_apply (dyr_ideleClassToRayClassS F H S T) σ c]
  have hvδ : vθToWθ ≫ δ = 0 := Rep.hom_ext <| DFunLike.ext _ _ fun k ↦ by
    change δfun (vθToWθ.hom k) = 0
    rw [hδ_spec (vθToWθ.hom k) (v := (kernel.ι θ).hom k) (c := 0)
      (dyr_rep_sq_apply (kernel.lift_ι θW (kernel.ι θ ≫ vToW) _).symm k)
      (by rw [map_zero]; exact (dyr_rep_comp_zero (kernel.condition θ) k).symm), map_zero]
  have hEx_uV : (ShortComplex.mk uToVθ vθToWθ huv).Exact := by
    rw [Rep.exact_iff_function_exact]; intro k; refine ⟨fun hk ↦ ?_, fun ⟨u, hu⟩ ↦ hu ▸ dyr_rep_comp_zero huv u⟩
    obtain ⟨j, hj⟩ := (hEx_VW _).1 (show vToW.hom ((kernel.ι θ).hom k) = 0 by
      rw [← dyr_rep_sq_apply (kernel.lift_ι θW (kernel.ι θ ≫ vToW) (by rw [Category.assoc, hcommW, kernel.condition_assoc, zero_comp])) k, hk, map_zero])
    obtain ⟨u, hu⟩ := ((Rep.exact_iff_function_exact _).1 hExU j).1
      (hInj_incl (by rw [← dyr_rep_sq_apply hcommJ j, hj, map_zero]; exact dyr_rep_comp_zero (kernel.condition θ) k))
    exact ⟨u, (Rep.mono_iff_injective (kernel.ι θ)).1 inferInstance (by
      dsimp only; rw [dyr_rep_sq_apply (kernel.lift_ι θ (smoothSUnitsToSmoothIdelesAux F H S T ≫ jToV) _) u, hu, hj])⟩
  have hEx_Vδ : (ShortComplex.mk vθToWθ δ hvδ).Exact := by
    rw [Rep.exact_iff_function_exact]; intro w; refine ⟨fun hw ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ dyr_rep_comp_zero hvδ k⟩
    obtain ⟨v, c, hv, hc⟩ := hδ_lift w
    obtain ⟨j, hj⟩ := ((Rep.exact_iff_function_exact _).1 hExCl c).1 ((hδ_spec w hv hc).symm.trans hw)
    obtain ⟨k, hk⟩ := dyr_rep_ker_mem θ (show θ.hom (v - jToV.hom j) = 0 by rw [map_sub, dyr_rep_sq_apply hcommJ j, hj, hc, sub_self])
    exact ⟨k, (Rep.mono_iff_injective (kernel.ι θW)).1 inferInstance (by
      rw [dyr_rep_sq_apply (kernel.lift_ι θW (kernel.ι θ ≫ vToW) _) k, hk, map_sub,
        dyr_rep_comp_zero hjvw j, sub_zero, hv])⟩
  have hEpi_δ : Epi δ := (Rep.epi_iff_surjective _).2 fun r ↦ by
    obtain ⟨c, hc⟩ := (Rep.epi_iff_surjective (dyr_ideleClassToRayClassS F H S T)).1 hEpiCl r
    obtain ⟨v, hv⟩ := (Rep.epi_iff_surjective θ).1 hepiθ (incl.hom c)
    obtain ⟨w, hw⟩ := dyr_rep_ker_mem θW (show θW.hom (vToW.hom v) = 0 by
      rw [dyr_rep_sq_apply hcommW v, hv]; exact dyr_rep_comp_zero (Rep.splittingModuleIncl_comp_splittingModuleProj _ _) c)
    exact ⟨w, by change δfun w = r; rw [hδ_spec w hw.symm hv.symm, hc]⟩
  exact ⟨huv, δ, hvδ, hEx_uV, hEx_Vδ, hEpi_δ, fun w v c hv hc ↦ hδ_spec w hv hc⟩

end Helpers

/-- Existence of an enriched Ritter–Weiss diagram for any disjoint finite sets `S, T` with `S`
containing all finite primes ramified in `H / F`. -/
theorem exists_richDiagram (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (hdisj : Disjoint S T)
    (hS_ram : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal)
    (C : DyadicPlaceChoice F H) :
    Nonempty (RichDiagram F H S T C) := by
  classical
  obtain ⟨top⟩ := exists_richTopData F H S T hdisj hS_ram C
  obtain ⟨bot⟩ := exists_richBottomData F H S top.S' top.hSS' hS_ram top.hcov top.wInf C.wFin
  let θ := richθ F H S T top.S' top.wInf C.wFin top.ψInf C.ψ
  let θW := smoothθW F H S top.S' top.wInf C.wFin
  let θY := TauCeti.permutationAugmentation ℤ (GalG F H) (PlacesAbove F H Finset.univ S)
  let jToV := richJToV F H S T top.S' top.hSS' top.hS'T top.wInf C.wFin
  let vToW := richVToW F H S T top.S' top.wInf C.wFin
  obtain ⟨hzU, hMonoU, hExU⟩ := dyr_smoothSUnitsToSmoothIdelesAux_exact F H S T
  obtain ⟨hzCl, hEpiCl, hExCl⟩ := dyr_ideleClassToRayClassS_exact F H S T
  have hcommJ : jToV ≫ θ = smoothIdelesToIdeleClassAux F H S T ≫
      Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H) :=
    top.comm_J S top.hSS'
  have hcommW : vToW ≫ θW = θ ≫
      Rep.splittingModuleProj (ideleClassRep F H) (globalFundamentalClass F H) :=
    top.comm_W
  let uToVθ : smoothSUnitsRep F H S T ⟶ kernel θ :=
    kernel.lift θ (smoothSUnitsToSmoothIdelesAux F H S T ≫ jToV) (by rw [Category.assoc, hcommJ, reassoc_of% hzU, zero_comp])
  let vθToWθ : kernel θ ⟶ kernel θW :=
    kernel.lift θW (kernel.ι θ ≫ vToW) (by rw [Category.assoc, hcommW, kernel.condition_assoc, zero_comp])
  let wθToBθ : kernel θW ⟶ kernel bot.θB :=
    kernel.lift bot.θB (kernel.ι θW ≫ bot.γ) (by rw [Category.assoc, bot.comm_γ, kernel.condition_assoc, zero_comp])
  let bθToYθ : kernel bot.θB ⟶ kernel θY :=
    kernel.lift θY (kernel.ι bot.θB ≫ bot.bToY) (by rw [Category.assoc, bot.comm_Y, kernel.condition_assoc, zero_comp])
  obtain ⟨huv, δ, hvδ, hEx_uV, hEx_Vδ, hEpi_δ, hδ_spec⟩ :=
    richTopSnake S T jToV vToW top.jToV_comp_vToW top.rowJVW_shortExact θ θW hcommJ hcommW
      top.epi_θ hzU hExU hzCl hEpiCl hExCl
  have hwθ_zero : wθToBθ ≫ bθToYθ = 0 := by
    rw [← cancel_mono (kernel.ι θY), Category.assoc, kernel.lift_ι, ← Category.assoc, kernel.lift_ι,
      Category.assoc, bot.γ_comp_bToY, comp_zero, zero_comp]
  have hMono_u : Mono uToVθ := by
    have : Mono (uToVθ ≫ kernel.ι θ) := by rw [kernel.lift_ι]; have := top.rowJVW_shortExact.mono_f; exact mono_comp _ _
    exact mono_of_mono _ (kernel.ι θ)
  have hMono_w : Mono wθToBθ := by
    have : Mono (wθToBθ ≫ kernel.ι bot.θB) := by rw [kernel.lift_ι]; have := bot.rowWBY_shortExact.mono_f; exact mono_comp _ _
    exact mono_of_mono _ (kernel.ι bot.θB)
  have hEx_WBY : (ShortComplex.mk wθToBθ bθToYθ hwθ_zero).Exact := by
    rw [Rep.exact_iff_function_exact]; intro b; refine ⟨fun hb ↦ ?_, fun ⟨w, hw⟩ ↦ hw ▸ dyr_rep_comp_zero hwθ_zero w⟩
    obtain ⟨w, hw⟩ := ((Rep.exact_iff_function_exact _).1 bot.rowWBY_shortExact.exact _).1
      (show bot.bToY.hom ((kernel.ι bot.θB).hom b) = 0 by
        rw [← dyr_rep_sq_apply (kernel.lift_ι θY (kernel.ι bot.θB ≫ bot.bToY) (by rw [Category.assoc, bot.comm_Y, kernel.condition_assoc, zero_comp])) b, hb, map_zero])
    have hAugMono : Mono (Rep.augmentationι ℤ (GalG F H)) := mono_of_isLimit_fork (Rep.augmentationιIsKernel ℤ (GalG F H))
    obtain ⟨k, hk⟩ := dyr_rep_ker_mem θW ((Rep.mono_iff_injective (Rep.augmentationι ℤ (GalG F H))).1 hAugMono
      (by rw [← dyr_rep_sq_apply bot.comm_γ w, hw, map_zero]; exact dyr_rep_comp_zero (kernel.condition bot.θB) b))
    exact ⟨k, (Rep.mono_iff_injective (kernel.ι bot.θB)).1 inferInstance
      (by rw [dyr_rep_sq_apply (kernel.lift_ι bot.θB (kernel.ι θW ≫ bot.γ) _) k, hk, hw])⟩
  have hEpi_θW : Epi θW := epi_smoothθW F H S top.S' top.hcov top.wInf C.wFin
  have hEpi_bθ : Epi bθToYθ := (Rep.epi_iff_surjective _).2 fun y ↦ by
    obtain ⟨b, hb⟩ := (Rep.epi_iff_surjective bot.bToY).1 bot.rowWBY_shortExact.epi_g ((kernel.ι θY).hom y)
    have hAugEx := ShortComplex.exact_of_f_is_kernel
      (ShortComplex.mk (Rep.augmentationι ℤ (GalG F H)) (Rep.augmentation ℤ (GalG F H)) (Rep.augmentationι_comp_augmentation ℤ (GalG F H)))
      (Rep.augmentationιIsKernel ℤ (GalG F H))
    obtain ⟨d, hd⟩ := ((Rep.exact_iff_function_exact _).1 hAugEx _).1
      (show (Rep.augmentation ℤ (GalG F H)).hom (bot.θB.hom b) = 0 by rw [← dyr_rep_sq_apply bot.comm_Y b, hb]; exact dyr_rep_comp_zero (kernel.condition θY) y)
    dsimp only at hd; obtain ⟨w, hw⟩ := (Rep.epi_iff_surjective θW).1 hEpi_θW d
    obtain ⟨b', hb'⟩ := dyr_rep_ker_mem bot.θB (show bot.θB.hom (b - bot.γ.hom w) = 0 by rw [map_sub, dyr_rep_sq_apply bot.comm_γ w, hw, hd, sub_self])
    exact ⟨b', (Rep.mono_iff_injective (kernel.ι θY)).1 inferInstance (by
      rw [dyr_rep_sq_apply (kernel.lift_ι θY (kernel.ι bot.θB ≫ bot.bToY) _) b', hb', map_sub, dyr_rep_comp_zero bot.γ_comp_bToY w, sub_zero, hb])⟩
  have hEx_bθ : (ShortComplex.mk wθToBθ (bθToYθ ≫ bot.ker_θY_iso.hom) (by rw [← Category.assoc, hwθ_zero, zero_comp])).Exact :=
    ShortComplex.exact_of_eq_epi_comp_of_eq_comp_mono _ (𝟙 _) wθToBθ bθToYθ bot.ker_θY_iso.hom (Category.id_comp _).symm rfl hwθ_zero hEx_WBY
  have hEx_uB : (ShortComplex.mk uToVθ (vθToWθ ≫ wθToBθ) (by rw [← Category.assoc, huv, zero_comp])).Exact :=
    ShortComplex.exact_of_eq_epi_comp_of_eq_comp_mono _ (𝟙 _) uToVθ vθToWθ wθToBθ (Category.id_comp _).symm rfl huv hEx_uV
  have hfin_U : Module.Finite ℤ (smoothSUnitsRep F H S T).V := by
    let _ : Finite ↥(primesAbove (𝓞 F) (𝓞 H) (S : Set _)) :=
      (primesAbove_finite (𝓞 F) (𝓞 H) (Set.toFinite _)).to_subtype
    have : AddGroup.FG (Additive ↥((primesAbove (𝓞 F) (𝓞 H) (S : Set _)).unit H)) :=
      AddGroup.fg_iff_mul_fg.mpr inferInstance
    have : AddGroup.FG (smoothSUnitsRep F H S T).V :=
      dyr_addGroup_fg_of_injective (Subgroup.inclusion (inf_le_left : RitterWeiss.smoothSUnits F H S T ≤ _)).toAdditive
        fun a b hab ↦ Additive.toMul.injective (Subtype.ext (congrArg
          (fun x : Additive ↥((primesAbove (𝓞 F) (𝓞 H) (S : Set _)).unit H) ↦ (x.toMul : Hˣ)) hab))
    exact dyr_rep_finite_of_fg _
  have hfin_Wθ : Module.Finite ℤ (kernel θW).V := by
    have := bot.fg_ker_θB
    have : AddGroup.FG (kernel bot.θB).V := by
      convert (@Module.Finite.iff_addGroup_fg (kernel bot.θB).V _).mp
        (by convert bot.fg_ker_θB; exact Subsingleton.elim _ _)
    have : AddGroup.FG (kernel θW).V :=
      dyr_addGroup_fg_of_injective wθToBθ.hom.toAddMonoidHom ((Rep.mono_iff_injective wθToBθ).1 hMono_w)
    exact dyr_rep_finite_of_fg _
  have hfin_Vθ : Module.Finite ℤ (kernel θ).V := dyr_moduleFinite_middle_of_exact uToVθ vθToWθ huv hEx_uV
  have hSES_θ : (ShortComplex.mk (kernel.ι θ) θ (kernel.condition θ)).ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel θ), mono_f := inferInstance, epi_g := top.epi_θ }
  obtain ⟨hzP1, hP1⟩ := dyr_shortExact_cokernel_comp vθToWθ wθToBθ δ (bθToYθ ≫ bot.ker_θY_iso.hom) hvδ
    (by rw [← Category.assoc, hwθ_zero, zero_comp]) hEx_Vδ hEpi_δ hEx_bθ hMono_w (epi_comp _ _)
  let clToNabla := hEx_Vδ.desc (wθToBθ ≫ cokernel.π (vθToWθ ≫ wθToBθ))
    (by change vθToWθ ≫ wθToBθ ≫ cokernel.π (vθToWθ ≫ wθToBθ) = 0; rw [← Category.assoc, cokernel.condition])
  let nablaToX := cokernel.desc (vθToWθ ≫ wθToBθ) (bθToYθ ≫ bot.ker_θY_iso.hom) (by rw [Category.assoc, reassoc_of% hwθ_zero, zero_comp, comp_zero])
  have hπ_desc : cokernel.π (vθToWθ ≫ wθToBθ) ≫ nablaToX = bθToYθ ≫ bot.ker_θY_iso.hom := cokernel.π_desc _ _ _
  have hwθ_bX : wθToBθ ≫ (cokernel.π (vθToWθ ≫ wθToBθ) ≫ nablaToX) = 0 := by rw [hπ_desc, ← Category.assoc, hwθ_zero, zero_comp]
  have hSE_wBX : (ShortComplex.mk wθToBθ (cokernel.π (vθToWθ ≫ wθToBθ) ≫ nablaToX) hwθ_bX).ShortExact :=
    ShortComplex.shortExact_of_iso
      (show ShortComplex.mk wθToBθ (bθToYθ ≫ bot.ker_θY_iso.hom)
          (by rw [← Category.assoc, hwθ_zero, zero_comp]) ≅
          ShortComplex.mk wθToBθ (cokernel.π (vθToWθ ≫ wθToBθ) ≫ nablaToX) hwθ_bX from
        ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp [hπ_desc]))
      (ShortComplex.ShortExact.mk' hEx_bθ hMono_w (epi_comp _ _))
  exact ⟨{
    top := top, bot := bot
    rw := {
      nabla := cokernel (vθToWθ ≫ wθToBθ), Vθ := kernel θ, Bθ := kernel bot.θB
      uToV := uToVθ, vToB := vθToWθ ≫ wθToBθ, bToNabla := cokernel.π (vθToWθ ≫ wθToBθ)
      uToV_comp_vToB := by rw [← Category.assoc, huv, zero_comp], vToB_comp_bToNabla := cokernel.condition _
      mono_uToV := hMono_u, exact_uV_vB := hEx_uB, exact_vB_bN := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
      epi_bToNabla := inferInstance, clToNabla := clToNabla, nablaToX := nablaToX
      clToNabla_comp_nablaToX := hzP1, p1_shortExact := hP1, fg_Vθ := hfin_Vθ
      ct_Vθ := fun U _ n ↦ TauCeti.TateCohomology.isZero_X₁_of_isZero_X₃_of_isZero_X₂
        ((Rep.shortExact_res U.subtype).2 hSES_θ) (n - 1) n (by omega)
        (isZero_tateCohomology_res_globalSplittingModule F H U (n - 1)) (top.ct_V U n)
      fg_Bθ := bot.fg_ker_θB, proj_Bθ := bot.proj_ker_θB }
    Wθ := kernel θW, vToWθ := vθToWθ, wθToBθ := wθToBθ, vToWθ_comp_wθToBθ := rfl
    mono_wθToBθ := hMono_w, wθToBθ_comp_bθToX := hwθ_bX, shortExact_wθ_bθ_X := hSE_wBX
    vθIso := Iso.refl _, wθIso := Iso.refl _, bθIso := Iso.refl _
    uToV_comm := by simp only [Iso.refl_hom, Category.id_comp]; dsimp only [uToVθ, θ, jToV]; exact kernel.lift_ι _ _ _
    vToW_comm := by dsimp only [vθToWθ, θW, θ, vToW]; simp only [Iso.refl_inv, Iso.refl_hom, Category.id_comp]; exact kernel.lift_ι _ _ _
    wToB_comm := by dsimp only [wθToBθ, θW]; simp only [Iso.refl_inv, Iso.refl_hom, Category.id_comp]; exact kernel.lift_ι _ _ _
    bToX_comm := by
      simp only [Iso.refl_inv, Category.id_comp, nablaToX, cokernel.π_desc_assoc]
      rw [Category.assoc, bot.ker_θY_iso.hom_inv_id_assoc]
      dsimp only [bθToYθ, θY]
      exact kernel.lift_ι _ _ _
    snake_comm := fun w v0 c hv hc ↦
      (congrArg clToNabla.hom (hδ_spec w v0 c (by simpa using hv) hc).symm).trans
        (dyr_rep_sq_apply (hEx_Vδ.g_desc (wθToBθ ≫ cokernel.π (vθToWθ ≫ wθToBθ)) _) w)
  }⟩

end Lib.BrumerStark.DyadicRW
