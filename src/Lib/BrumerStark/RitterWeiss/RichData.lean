module

public import Lib.BrumerStark.RitterWeiss.RichBottomComponent
public import Lib.BrumerStark.RitterWeiss.RichTop
import Lib.BrumerStark.RitterWeiss.RichBottom
import Lib.BrumerStark.RitterWeiss.RichDataSnake
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi

/-!
# Enriched Ritter–Weiss Diagram Data (`RichDiagram`)

Combines `RichTopData` and `RichBottomData` with the snake-lemma construction of
`RitterWeissData F H S T` (DK Appendix A, Definition A.2, eqs. (146)–(148)), exposing the exact
compatibility identities needed by `RichSelmerBridge`, `RichLift`, `MinusRank`, `MinusPresentation`,
`TransposeDuality`, and `ExtensionClass`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped NumberField MonoidAlgebra AdicCompletionExtension Pointwise

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace Lib.BrumerStark.RitterWeiss

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H] [IsGalois F H]

/-- Enriched Ritter–Weiss diagram data bundling `RichTopData`, `RichBottomData`, `RitterWeissData`,
the intermediate module `Wθ`, and the exact snake-lemma and kernel compatibilities for a prescribed
`PlaceChoice`. -/
structure RichDiagram (S T : Finset (HeightOneSpectrum (𝓞 F))) (C : PlaceChoice F H) where
  top : RichTopData F H S T C
  bot : RichBottomData F H S top.S' top.hSS' top.wInf C.wFin
  rw : RitterWeissData F H S T
  Wθ : Rep ℤ (GalG F H)
  vToWθ : rw.Vθ ⟶ Wθ
  wθToBθ : Wθ ⟶ rw.Bθ
  vToWθ_comp_wθToBθ : vToWθ ≫ wθToBθ = rw.vToB
  mono_wθToBθ : Mono wθToBθ
  wθToBθ_comp_bθToX : wθToBθ ≫ (rw.bToNabla ≫ rw.nablaToX) = 0
  shortExact_wθ_bθ_X :
    (ShortComplex.mk wθToBθ (rw.bToNabla ≫ rw.nablaToX) wθToBθ_comp_bθToX).ShortExact
  vθIso : rw.Vθ ≅ kernel (richθ F H S T top.S' top.wInf C.wFin top.ψInf C.ψ)
  wθIso : Wθ ≅ kernel (smoothθW F H S top.S' top.wInf C.wFin)
  bθIso : rw.Bθ ≅ kernel bot.θB
  uToV_comm :
    rw.uToV ≫ vθIso.hom ≫
        kernel.ι (richθ F H S T top.S' top.wInf C.wFin top.ψInf C.ψ) =
      smoothSUnitsToSmoothIdelesAux F H S T ≫
        richJToV F H S T top.S' top.hSS' top.hS'T top.wInf C.wFin
  vToW_comm :
    vθIso.inv ≫ vToWθ ≫ wθIso.hom ≫ kernel.ι (smoothθW F H S top.S' top.wInf C.wFin) =
      kernel.ι (richθ F H S T top.S' top.wInf C.wFin top.ψInf C.ψ) ≫
        richVToW F H S T top.S' top.wInf C.wFin
  wToB_comm :
    wθIso.inv ≫ wθToBθ ≫ bθIso.hom ≫ kernel.ι bot.θB =
      kernel.ι (smoothθW F H S top.S' top.wInf C.wFin) ≫ bot.γ
  bToX_comm :
    bθIso.inv ≫ rw.bToNabla ≫ rw.nablaToX ≫ bot.ker_θY_iso.inv ≫
        kernel.ι (TauCeti.permutationAugmentation ℤ (GalG F H) (PlacesAbove F H Finset.univ S)) =
      kernel.ι bot.θB ≫ bot.bToY
  snake_comm : ∀ (w : Wθ.V) (v0 : (smoothV F H T top.S' top.wInf C.wFin).V)
      (c : (ideleClassRep F H).V),
    (richVToW F H S T top.S' top.wInf C.wFin).hom v0 =
      (kernel.ι (smoothθW F H S top.S' top.wInf C.wFin)).hom (wθIso.hom.hom w) →
    (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)).hom c =
      (richθ F H S T top.S' top.wInf C.wFin top.ψInf C.ψ).hom v0 →
    rw.clToNabla.hom (Additive.ofMul (ideleClassToRayClassSHom F H S T c.toMul)) =
      rw.bToNabla.hom (wθToBθ.hom w)

/-- Free `ℤ[G]`-basis of `rd.rw.Bθ.ρ.asModule` transported along `rd.bθIso`. -/
def RichDiagram.basisBθ {S T : Finset (HeightOneSpectrum (𝓞 F))} {C : PlaceChoice F H}
    (rd : RichDiagram F H S T C) :
    Module.Basis (Fin rd.bot.rankB) (MonoidAlgebra ℤ (GalG F H)) rd.rw.Bθ.ρ.asModule :=
  rd.bot.basisKerθB.map
    (Rep.equivalenceModuleMonoidAlgebra.functor.mapIso rd.bθIso.symm).toLinearEquiv

/-- The global module `V = V₀ ⊞ J_rest` of `rd`. -/
abbrev RichDiagram.V {S T : Finset (HeightOneSpectrum (𝓞 F))} {C : PlaceChoice F H}
    (rd : RichDiagram F H S T C) : Rep ℤ (GalG F H) :=
  smoothV F H T rd.top.S' rd.top.wInf C.wFin

/-- The local-to-global map `θ : V ⟶ 𝔒` of `rd`. -/
abbrev RichDiagram.θ {S T : Finset (HeightOneSpectrum (𝓞 F))} {C : PlaceChoice F H}
    (rd : RichDiagram F H S T C) : rd.V ⟶ globalSplittingModule F H :=
  richθ F H S T rd.top.S' rd.top.wInf C.wFin rd.top.ψInf C.ψ

/-- The projection `V ⟶ W` of `rd`. -/
abbrev RichDiagram.vToW {S T : Finset (HeightOneSpectrum (𝓞 F))} {C : PlaceChoice F H}
    (rd : RichDiagram F H S T C) : rd.V ⟶ smoothW F H S rd.top.S' rd.top.wInf C.wFin :=
  richVToW F H S T rd.top.S' rd.top.wInf C.wFin

/-- Existence of an enriched Ritter–Weiss diagram for any disjoint finite sets `S, T` with `S`
containing all finite primes ramified in `H / F` and any prescribed `PlaceChoice`. -/
theorem exists_richDiagram (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (hdisj : Disjoint S T)
    (hS_ram : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal)
    (C : PlaceChoice F H) :
    Nonempty (RichDiagram F H S T C) := by
  classical
  obtain ⟨top⟩ := exists_richTopData F H S T hdisj hS_ram C
  obtain ⟨bot⟩ := exists_richBottomData F H S top.S' top.hSS' hS_ram top.hcov top.wInf C.wFin
  let θ := richθ F H S T top.S' top.wInf C.wFin top.ψInf C.ψ
  let θW := smoothθW F H S top.S' top.wInf C.wFin
  let θY := TauCeti.permutationAugmentation ℤ (GalG F H) (PlacesAbove F H Finset.univ S)
  let jToV := richJToV F H S T top.S' top.hSS' top.hS'T top.wInf C.wFin
  let vToW := richVToW F H S T top.S' top.wInf C.wFin
  obtain ⟨hzU, hMonoU, hExU⟩ := smoothSUnitsToSmoothIdelesAux_exact F H S T
  obtain ⟨hzCl, hEpiCl, hExCl⟩ := ideleClassToRayClassS_exact F H S T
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
    rw [Rep.exact_iff_function_exact]; intro b; refine ⟨fun hb ↦ ?_, fun ⟨w, hw⟩ ↦ hw ▸ rep_comp_zero hwθ_zero w⟩
    obtain ⟨w, hw⟩ := ((Rep.exact_iff_function_exact _).1 bot.rowWBY_shortExact.exact _).1
      (show bot.bToY.hom ((kernel.ι bot.θB).hom b) = 0 by
        rw [← rep_sq_apply (kernel.lift_ι θY (kernel.ι bot.θB ≫ bot.bToY) (by rw [Category.assoc, bot.comm_Y, kernel.condition_assoc, zero_comp])) b, hb, map_zero])
    have hAugMono : Mono (Rep.augmentationι ℤ (GalG F H)) := mono_of_isLimit_fork (Rep.augmentationιIsKernel ℤ (GalG F H))
    obtain ⟨k, hk⟩ := richData_rep_ker_mem θW ((Rep.mono_iff_injective (Rep.augmentationι ℤ (GalG F H))).1 hAugMono
      (by rw [← rep_sq_apply bot.comm_γ w, hw, map_zero]; exact rep_comp_zero (kernel.condition bot.θB) b))
    exact ⟨k, (Rep.mono_iff_injective (kernel.ι bot.θB)).1 inferInstance
      (by rw [rep_sq_apply (kernel.lift_ι bot.θB (kernel.ι θW ≫ bot.γ) _) k, hk, hw])⟩
  have hEpi_θW : Epi θW := epi_smoothθW F H S top.S' top.hcov top.wInf C.wFin
  have hEpi_bθ : Epi bθToYθ := (Rep.epi_iff_surjective _).2 fun y ↦ by
    obtain ⟨b, hb⟩ := (Rep.epi_iff_surjective bot.bToY).1 bot.rowWBY_shortExact.epi_g ((kernel.ι θY).hom y)
    have hAugEx := ShortComplex.exact_of_f_is_kernel
      (ShortComplex.mk (Rep.augmentationι ℤ (GalG F H)) (Rep.augmentation ℤ (GalG F H)) (Rep.augmentationι_comp_augmentation ℤ (GalG F H)))
      (Rep.augmentationιIsKernel ℤ (GalG F H))
    obtain ⟨d, hd⟩ := ((Rep.exact_iff_function_exact _).1 hAugEx _).1
      (show (Rep.augmentation ℤ (GalG F H)).hom (bot.θB.hom b) = 0 by rw [← rep_sq_apply bot.comm_Y b, hb]; exact rep_comp_zero (kernel.condition θY) y)
    dsimp only at hd; obtain ⟨w, hw⟩ := (Rep.epi_iff_surjective θW).1 hEpi_θW d
    obtain ⟨b', hb'⟩ := richData_rep_ker_mem bot.θB (show bot.θB.hom (b - bot.γ.hom w) = 0 by rw [map_sub, rep_sq_apply bot.comm_γ w, hw, hd, sub_self])
    exact ⟨b', (Rep.mono_iff_injective (kernel.ι θY)).1 inferInstance (by
      rw [rep_sq_apply (kernel.lift_ι θY (kernel.ι bot.θB ≫ bot.bToY) _) b', hb', map_sub, rep_comp_zero bot.γ_comp_bToY w, sub_zero, hb])⟩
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
      addGroup_fg_of_injective (Subgroup.inclusion (inf_le_left : smoothSUnits F H S T ≤ _)).toAdditive
        fun a b hab ↦ Additive.toMul.injective (Subtype.ext (congrArg
          (fun x : Additive ↥((primesAbove (𝓞 F) (𝓞 H) (S : Set _)).unit H) ↦ (x.toMul : Hˣ)) hab))
    exact rep_finite_of_fg _
  have hfin_Wθ : Module.Finite ℤ (kernel θW).V := by
    have := bot.fg_ker_θB
    have : AddGroup.FG (kernel bot.θB).V := by
      convert (@Module.Finite.iff_addGroup_fg (kernel bot.θB).V _).mp
        (by convert bot.fg_ker_θB; exact Subsingleton.elim _ _)
    have : AddGroup.FG (kernel θW).V :=
      addGroup_fg_of_injective wθToBθ.hom.toAddMonoidHom ((Rep.mono_iff_injective wθToBθ).1 hMono_w)
    exact rep_finite_of_fg _
  have hfin_Vθ : Module.Finite ℤ (kernel θ).V := moduleFinite_middle_of_exact uToVθ vθToWθ huv hEx_uV
  have hSES_θ : (ShortComplex.mk (kernel.ι θ) θ (kernel.condition θ)).ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel θ), mono_f := inferInstance, epi_g := top.epi_θ }
  obtain ⟨hzP1, hP1⟩ := shortExact_cokernel_comp vθToWθ wθToBθ δ (bθToYθ ≫ bot.ker_θY_iso.hom) hvδ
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
        (rep_sq_apply (hEx_Vδ.g_desc (wθToBθ ≫ cokernel.π (vθToWθ ≫ wθToBθ)) _) w)
  }⟩

end Lib.BrumerStark.RitterWeiss
