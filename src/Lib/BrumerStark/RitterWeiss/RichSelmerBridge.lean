module

public import Lib.BrumerStark.RitterWeiss.RichData
import Lib.BrumerStark.RitterWeiss.RichDataRayClass
import Lib.BrumerStark.RitterWeiss.RichSelmerBridgeAux
import Lib.BrumerStark.RitterWeiss.RichSelmerBridgeCoords
import Lib.BrumerStark.RitterWeiss.RichSelmerBridgeDual

/-!
# Selmer-Presentation Bridge for `RichDiagram` (DK Appendix A.4, eqs. (155)–(158))

Relates the Ritter–Weiss presentation `Vθ → Wθ` of a `RichDiagram F H S T` to the finite-unit
Selmer presentation `Hom_ℤ(O_{H,S',T}^×, ℤ) / Y_{H, S' \ S}` (`SelmerPresentationModule`):
constructs `(W')θ` (for the auxiliary set `S'` with `Cl_{S'}^T(H) = 1`), the short exact sequence
`0 → U_{H,S',T} → Vθ → (W')θ → 0` with `(W')θ` free over `ℤ`, and identifies the image of
`Hom_ℤ(Wθ, ℤ)` in `Hom_ℤ(U_{H,S',T}, ℤ)` with `divisorFunctionalsOnSUnits F H S S' T`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped NumberField MonoidAlgebra AdicCompletionExtension

namespace Lib.BrumerStark.RitterWeiss

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H] [IsGalois F H]

/-- Auxiliary bridge data comparing `Vθ → Wθ` with the `S'`-level quotient `(W')θ` and
`divisorFunctionalsOnSUnits F H S rd.top.S' T` (DK Appendix A.4, eqs. (155)–(158)). -/
structure RichSelmerBridge {S T : Finset (HeightOneSpectrum (𝓞 F))} {C : PlaceChoice F H}
    (rd : RichDiagram F H S T C) where
  W'θ : Rep ℤ (GalG F H)
  free_W'θ : Module.Free ℤ W'θ.V
  u'ToVθ : smoothSUnitsRep F H rd.top.S' T ⟶ rd.rw.Vθ
  wθToW'θ : rd.Wθ ⟶ W'θ
  u'ToVθ_comp : u'ToVθ ≫ rd.vToWθ ≫ wθToW'θ = 0
  u'V_W'_shortExact :
    (ShortComplex.mk u'ToVθ (rd.vToWθ ≫ wθToW'θ) u'ToVθ_comp).ShortExact
  range_dual_u'vToWθ :
    ∀ φ : Additive (Lib.BrumerStark.smoothSUnits F H rd.top.S' T) →+ ℤ,
      φ ∈ divisorFunctionalsOnSUnits F H S rd.top.S' T ↔
        ∃ ψ : rd.Wθ.V →+ ℤ, ∀ u,
          φ u = ψ (rd.vToWθ.hom (u'ToVθ.hom
            (Additive.ofMul ((smoothSUnitsEquiv F H rd.top.S' T).symm (Additive.toMul u)))))

/-- Every `RichDiagram` admits a `RichSelmerBridge` (DK Appendix A.4, eqs. (155)–(158)). -/
theorem exists_richSelmerBridge {S T : Finset (HeightOneSpectrum (𝓞 F))} {C : PlaceChoice F H}
    (hS_ram : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal)
    (rd : RichDiagram F H S T C) :
    Nonempty (RichSelmerBridge F H rd) := by
  classical
  let θ := richθ F H S T rd.top.S' rd.top.wInf rd.top.wFin rd.top.ψInf rd.top.ψFin
  let θW := smoothθW F H S rd.top.S' rd.top.wInf rd.top.wFin
  let θW' := smoothθW F H rd.top.S' rd.top.S' rd.top.wInf rd.top.wFin
  let W'θ := kernel θW'
  have hfree_W'θ : Module.Free ℤ W'θ.V := bridge_free_W'θ F H hS_ram rd
  let j'ToV := richJToV F H rd.top.S' T rd.top.S' Finset.Subset.rfl rd.top.hS'T rd.top.wInf rd.top.wFin
  obtain ⟨hzU, -, -⟩ := smoothSUnitsToSmoothIdelesAux_exact F H rd.top.S' T
  have hcommJ : j'ToV ≫ θ = smoothIdelesToIdeleClassAux F H rd.top.S' T ≫
      Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H) :=
    rd.top.comm_J rd.top.S' Finset.Subset.rfl
  have hu'V_comp : (smoothSUnitsToSmoothIdelesAux F H rd.top.S' T ≫ j'ToV) ≫ θ = 0 := by
    rw [Category.assoc, hcommJ, reassoc_of% hzU, zero_comp]
  let u'ToKer : smoothSUnitsRep F H rd.top.S' T ⟶ kernel θ :=
    kernel.lift θ (smoothSUnitsToSmoothIdelesAux F H rd.top.S' T ≫ j'ToV) hu'V_comp
  let u'ToVθ : smoothSUnitsRep F H rd.top.S' T ⟶ rd.rw.Vθ := u'ToKer ≫ rd.vθIso.inv
  let wToW' := smoothWToW' F H S rd.top.S' rd.top.wInf rd.top.wFin
  have hwθ := smoothWToW'_comp_θW' F H S rd.top.S' rd.top.wInf rd.top.wFin
  let wθToW'θ : rd.Wθ ⟶ W'θ := rd.wθIso.hom ≫
    kernel.lift θW' (kernel.ι θW ≫ wToW') (by rw [Category.assoc, hwθ, kernel.condition])
  let kerToW' : kernel θ ⟶ W'θ := rd.vθIso.inv ≫ rd.vToWθ ≫ wθToW'θ
  have hkerToW' : kerToW' ≫ kernel.ι θW' =
      kernel.ι θ ≫ richVToW F H rd.top.S' T rd.top.S' rd.top.wInf rd.top.wFin := by
    dsimp only [kerToW', wθToW'θ]
    rw [Category.assoc, Category.assoc, Category.assoc, kernel.lift_ι,
      reassoc_of% rd.vToW_comm, richVToW_comp_smoothWToW']
  have hu'ToKer_comp : u'ToKer ≫ kerToW' = 0 := equalizer.hom_ext <| by
    rw [Category.assoc, hkerToW', ← Category.assoc, kernel.lift_ι, Category.assoc,
      rd.top.j'ToV_comp_vToW', comp_zero, zero_comp]
  have hu'ToVθ_comp : u'ToVθ ≫ rd.vToWθ ≫ wθToW'θ = 0 := by
    simpa only [u'ToVθ, kerToW', Category.assoc] using hu'ToKer_comp
  have hSE_C := Rep.splittingModuleSES_shortExact (ideleClassRep F H) (globalFundamentalClass F H)
  rw [Rep.splittingModuleSES_def] at hSE_C
  have hSE_ker := snake_kernel_shortExact_rep
    (smoothSUnits_to_ideleClass_zero F H rd.top.S' T)
    (smoothSUnits_ideleClass_shortExact F H rd.top.S' T rd.top.hray)
    rd.top.j'ToV_comp_vToW' rd.top.rowJVW'_shortExact
    (Rep.splittingModuleIncl_comp_splittingModuleProj _ _) hSE_C
    θ θW' hcommJ rd.top.comm_W'
    u'ToKer (kernel.lift_ι θ _ _) kerToW' hkerToW' hu'ToKer_comp
  have hSE_bridge : (ShortComplex.mk u'ToVθ (rd.vToWθ ≫ wθToW'θ) hu'ToVθ_comp).ShortExact :=
    ShortComplex.shortExact_of_iso
      (ShortComplex.isoMk (S₁ := ShortComplex.mk u'ToKer kerToW' hu'ToKer_comp)
        (Iso.refl _) rd.vθIso.symm (Iso.refl _)
        (by rw [Iso.refl_hom, Category.id_comp]; rfl)
        (by rw [Iso.refl_hom, Category.comp_id]; rfl)) hSE_ker
  have h_uW : u'ToVθ ≫ rd.vToWθ ≫ rd.wθIso.hom ≫ kernel.ι θW =
      smoothSUnitsToSmoothIdelesAux F H rd.top.S' T ≫ j'ToV ≫
        richVToW F H S T rd.top.S' rd.top.wInf rd.top.wFin := by
    dsimp only [u'ToVθ]
    rw [Category.assoc, rd.vToW_comm, ← Category.assoc, kernel.lift_ι,
      Category.assoc]
  exact ⟨⟨W'θ, hfree_W'θ, u'ToVθ, wθToW'θ, hu'ToVθ_comp, hSE_bridge,
    bridge_range_dual_aux F H rd.top.hS'T rd.top.hcov rd.top.wInf rd.top.wFin rd.vToWθ rd.wθIso
      u'ToVθ h_uW⟩⟩

end Lib.BrumerStark.RitterWeiss
