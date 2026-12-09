module

public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.PuncturedCuspHartogs
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.CompleteLocalDescent
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.CocycleNaturality
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.PuncturedTransport
import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction.CompletedLocIso
import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction.GenericLocMap

/-!
# Canonical Base-Change Morphism from Generic to Closed Punctured Formal Cusp

For any `D : FormalCuspChartData (F := F) O' toBase` over a complete DVR `O'` with
`[D.U.FiniteIndex]`, `hL_ne : D.L ≠ ⊥`, and `hg : 2 ≤ Module.finrank ℚ F`:
1. `augIdeal_comap_iotaT` and `augIdeal_map_iotaT`: the canonical coefficient base-change
   `D.iotaT : D.T →+* D.TK` satisfies `I_aug(K).comap D.iotaT = I_aug(O')` and
   `I_aug(O').map D.iotaT = I_aug(K)` (from `formalRingQ0Lat_locCompletion_surjective`).
2. `puncturedGenericToClosed`: restriction of `Spec.map (CommRingCat.ofHom D.iotaT)` to
   `(formalPuncturedCusp D.TK I_aug(K)).toScheme ⟶ (formalPuncturedCusp D.T I_aug(O')).toScheme`.
3. `puncturedGenericToClosed_comp_mor`: for any `B : CompletedStalkHFracBundle D` and open
   `U : Y.Opens` with `hbdry_c` and `hbdry_η`,
   `puncturedGenericToClosed hg D hL_ne ≫ B.puncturedClosedMor hg hL_ne U hbdry_c =
     B.puncturedGenericMor U hbdry_η`.
4. `puncturedGenericToClosed_appTop_globalRingHom` and `hartogs_puncturedGenericToClosed_appTop`:
   compatibility with `puncturedCuspGlobalRingHom` and the Hartogs equivalence.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing NumberField TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
open Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
open Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary

section PuncturedGenToClosed

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
  [IsAdicComplete (maximalIdeal O') O'] {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O')}

/-- Constant-coefficient compatibility of `D.iotaT : D.T →+* D.TK`. -/
theorem constCoeffHom_iotaT (D : FormalCuspChartData (F := F) O' toBase) (t : D.T) :
    FormalRingQ0Lat.constCoeffHom (FractionRing O') (D.iotaT t) =
      algebraMap O' (FractionRing O') (FormalRingQ0Lat.constCoeffHom O' t) :=
  rfl

/-- The preimage of `augIdeal (FractionRing O')` under `D.iotaT` is `augIdeal O'`. -/
theorem augIdeal_comap_iotaT (D : FormalCuspChartData (F := F) O' toBase) :
    (FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi) (hL_hi := D.hL)
        (U := D.U) (hU := D.hU) (hUL := D.hUL) (FractionRing O')).comap D.iotaT =
      FormalRingQ0Lat.augIdeal O' := by
  ext t
  rw [Ideal.mem_comap, formalRingQ0Lat_mem_augIdeal_iff, formalRingQ0Lat_mem_augIdeal_iff,
    constCoeffHom_iotaT]
  exact map_eq_zero_iff (algebraMap O' (FractionRing O'))
    (IsFractionRing.injective O' (FractionRing O'))

private lemma maximalIdeal_le_map_of_surjective {A B : Type} [CommRing A] [IsLocalRing A]
    [CommRing B] [IsLocalRing B] (f : A →+* B) (hf : Function.Surjective f) :
    maximalIdeal B ≤ (maximalIdeal A).map f := by
  intro y hy
  obtain ⟨x, rfl⟩ := hf y
  refine Ideal.mem_map_of_mem f ((mem_maximalIdeal x).mpr fun hx ↦ ?_)
  exact (mem_maximalIdeal (f x)).mp hy (hx.map f)

private lemma maximalIdeal_le_map_of_locCompletion_surj
    {T T_K : Type} [CommRing T] [IsNoetherianRing T]
    [CommRing T_K] [IsLocalRing T_K] [IsAdicComplete (maximalIdeal T_K) T_K]
    (I : Ideal T) [I.IsPrime] (ι : T →+* T_K)
    (ι_loc : Localization.AtPrime I →+* T_K)
    (hι_loc : ι_loc.comp (algebraMap T (Localization.AtPrime I)) = ι)
    (hle : (maximalIdeal (Localization.AtPrime I)).map ι_loc ≤ maximalIdeal T_K)
    (hsurj : Function.Surjective
      (adicCompletionLiftHom (maximalIdeal (Localization.AtPrime I)) (maximalIdeal T_K) ι_loc hle)) :
    maximalIdeal T_K ≤ I.map ι := by
  let T_loc := Localization.AtPrime I
  let _ : IsNoetherianRing T_loc :=
    IsLocalization.isNoetherianRing I.primeCompl T_loc inferInstance
  let A := AdicCompletion (maximalIdeal T_loc) T_loc
  let _ : IsLocalRing A :=
    TauCeti.AdicCompletion.isLocalRing_of_le le_rfl (IsNoetherian.noetherian _)
  have hmax_A : maximalIdeal A = (maximalIdeal T_loc).map (algebraMap T_loc A) :=
    TauCeti.AdicCompletion.maximalIdeal_eq_map_of_le le_rfl (IsNoetherian.noetherian _)
  let lift_loc : A →+* T_K :=
    adicCompletionLiftHom (maximalIdeal T_loc) (maximalIdeal T_K) ι_loc hle
  have hcomp_A : lift_loc.comp (algebraMap T_loc A) = ι_loc :=
    RingHom.ext fun x ↦ adicCompletionLiftHom_of (maximalIdeal T_loc) (maximalIdeal T_K)
      ι_loc hle x
  refine (maximalIdeal_le_map_of_surjective lift_loc hsurj).trans (le_of_eq ?_)
  rw [hmax_A, Ideal.map_map, hcomp_A, ← IsLocalization.AtPrime.map_eq_maximalIdeal I T_loc,
    Ideal.map_map, hι_loc]

/-- The extension of `augIdeal O'` along `D.iotaT : D.T →+* D.TK` equals
`augIdeal (FractionRing O')`. -/
theorem augIdeal_map_iotaT (hg : 2 ≤ Module.finrank ℚ F)
    (D : FormalCuspChartData (F := F) O' toBase) [D.U.FiniteIndex] (hL_ne : D.L ≠ ⊥) :
    (FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi) (hL_hi := D.hL)
        (U := D.U) (hU := D.hU) (hUL := D.hUL) O').map D.iotaT =
      FormalRingQ0Lat.augIdeal (FractionRing O') := by
  let I_aug := FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi) (hL_hi := D.hL)
    (U := D.U) (hU := D.hU) (hUL := D.hUL) O'
  have hle_fwd : I_aug.map D.iotaT ≤ FormalRingQ0Lat.augIdeal (FractionRing O') :=
    Ideal.map_le_iff_le_comap.mpr (augIdeal_comap_iotaT D).ge
  refine le_antisymm hle_fwd ?_
  let _ : I_aug.IsPrime := isPrime_augIdeal_of_isDomain O'
  let _ : IsNoetherianRing D.T := isNoetherianRing_formalRingQ0Lat_of_ne_bot hg hL_ne O'
  let _ : IsLocalRing D.TK := isLocalRing_formalRingQ0Lat
  let _ : IsAdicComplete (maximalIdeal D.TK) D.TK :=
    isAdicComplete_maximalIdeal_formalRingQ0Lat_field hg hL_ne (FractionRing O')
      (hL := D.hL) (hU := D.hU) (hUL := D.hUL)
  let T_loc := Localization.AtPrime I_aug
  have hle_loc : (maximalIdeal T_loc).map (augLocIota D) ≤ maximalIdeal D.TK := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal I_aug T_loc, Ideal.map_map]
    refine Ideal.map_le_iff_le_comap.mpr fun a ha ↦ ?_
    rw [Ideal.mem_comap, maximalIdeal_formalRingQ0Lat_field_eq_augIdeal (FractionRing O'),
      RingHom.comp_apply, augLocIota, IsLocalization.lift_eq]
    exact hle_fwd (Ideal.mem_map_of_mem D.iotaT ha)
  have hsurj : Function.Surjective
      (adicCompletionLiftHom (maximalIdeal T_loc) (maximalIdeal D.TK) (augLocIota D) hle_loc) :=
    formalRingQ0Lat_locCompletion_surjective hg hL_ne O' (hL := D.hL) (hU := D.hU) (hUL := D.hUL)
  have hι_loc : (augLocIota D).comp (algebraMap D.T T_loc) = D.iotaT := by
    ext t
    rw [RingHom.comp_apply, augLocIota, IsLocalization.lift_eq]
  refine (maximalIdeal_formalRingQ0Lat_field_eq_augIdeal (FractionRing O')).symm.le.trans ?_
  exact maximalIdeal_le_map_of_locCompletion_surj I_aug D.iotaT (augLocIota D) hι_loc hle_loc hsurj

/-- `Spec.map D.iotaT` maps the generic punctured formal cusp into the closed punctured formal
cusp. -/
theorem formalPuncturedCusp_iotaT_landsIn (hg : 2 ≤ Module.finrank ℚ F)
    (D : FormalCuspChartData (F := F) O' toBase) [D.U.FiniteIndex] (hL_ne : D.L ≠ ⊥) :
    Set.range ((formalPuncturedCusp D.TK (FormalRingQ0Lat.augIdeal (FractionRing O'))).ι ≫
        Spec.map (CommRingCat.ofHom D.iotaT)) ⊆
      Set.range (formalPuncturedCusp D.T (FormalRingQ0Lat.augIdeal O')).ι := by
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨x, rfl⟩
  change Spec.map (CommRingCat.ofHom D.iotaT)
      ((formalPuncturedCusp D.TK (FormalRingQ0Lat.augIdeal (FractionRing O'))).ι x) ∈
    formalPuncturedCusp D.T (FormalRingQ0Lat.augIdeal O')
  rw [mem_formalPuncturedCusp_iff]
  intro hle
  have hmap : FormalRingQ0Lat.augIdeal (FractionRing O') ≤
      ((formalPuncturedCusp D.TK (FormalRingQ0Lat.augIdeal (FractionRing O'))).ι x).asIdeal :=
    (augIdeal_map_iotaT hg D hL_ne).symm.le.trans (Ideal.map_le_iff_le_comap.mpr hle)
  exact (mem_formalPuncturedCusp_iff.mp x.2) hmap

/-- Canonical base-change morphism from the generic-fiber punctured formal cusp spectrum to the
closed-point punctured formal cusp spectrum, induced by `D.iotaT : D.T →+* D.TK`. -/
def puncturedGenericToClosed (hg : 2 ≤ Module.finrank ℚ F)
    (D : FormalCuspChartData (F := F) O' toBase) [D.U.FiniteIndex] (hL_ne : D.L ≠ ⊥) :
    (formalPuncturedCusp D.TK (FormalRingQ0Lat.augIdeal (FractionRing O'))).toScheme ⟶
      (formalPuncturedCusp D.T (FormalRingQ0Lat.augIdeal O')).toScheme :=
  IsOpenImmersion.lift (formalPuncturedCusp D.T (FormalRingQ0Lat.augIdeal O')).ι
    ((formalPuncturedCusp D.TK (FormalRingQ0Lat.augIdeal (FractionRing O'))).ι ≫
      Spec.map (CommRingCat.ofHom D.iotaT))
    (formalPuncturedCusp_iotaT_landsIn hg D hL_ne)

theorem puncturedGenericToClosed_comp_ι (hg : 2 ≤ Module.finrank ℚ F)
    (D : FormalCuspChartData (F := F) O' toBase) [D.U.FiniteIndex] (hL_ne : D.L ≠ ⊥) :
    puncturedGenericToClosed hg D hL_ne ≫
        (formalPuncturedCusp D.T (FormalRingQ0Lat.augIdeal O')).ι =
      (formalPuncturedCusp D.TK (FormalRingQ0Lat.augIdeal (FractionRing O'))).ι ≫
        Spec.map (CommRingCat.ofHom D.iotaT) :=
  IsOpenImmersion.lift_fac _ _ _

/-- Compatibility of `Spec.map D.iotaT` with the completed-stalk morphisms to `Y`. -/
theorem specMap_iotaT_comp_fromSpecStalk (D : FormalCuspChartData (F := F) O' toBase)
    (B : CompletedStalkHFracBundle D) :
    Spec.map (CommRingCat.ofHom D.iotaT) ≫
        Spec.map (CommRingCat.ofHom (B.e_cl.toRingHom.comp
          (algebraMap (Y.presheaf.stalk D.c) _))) ≫
        Y.fromSpecStalk D.c =
      Spec.map (CommRingCat.ofHom (B.e_gen.toRingHom.comp
          (algebraMap (Y.presheaf.stalk D.genericPoint) _))) ≫
        Y.fromSpecStalk D.genericPoint := by
  have hL : Spec.map (CommRingCat.ofHom D.iotaT) ≫
        (Spec.map (CommRingCat.ofHom (B.e_cl.toRingHom.comp
          (algebraMap (Y.presheaf.stalk D.c) _))) ≫
        Spec.map (Y.presheaf.germ D.W D.c D.hc_mem)) =
      Spec.map (CommRingCat.ofHom D.genericChartHom) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    refine RingHom.ext fun a ↦ ?_
    change D.iotaT (B.e_cl (AdicCompletion.of (maximalIdeal (Y.presheaf.stalk D.c))
        (Y.presheaf.stalk D.c) (Y.presheaf.germ D.W D.c D.hc_mem a))) = D.iotaT (D.φ a)
    rw [B.e_cl_of, D.hψ_germ]
  have hR : Spec.map (CommRingCat.ofHom (B.e_gen.toRingHom.comp
          (algebraMap (Y.presheaf.stalk D.genericPoint) _))) ≫
        Spec.map (Y.presheaf.germ D.W D.genericPoint D.genericPoint_mem) =
      Spec.map (CommRingCat.ofHom D.genericChartHom) := by
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    refine RingHom.ext fun a ↦ ?_
    change B.e_gen (AdicCompletion.of (maximalIdeal (Y.presheaf.stalk D.genericPoint))
        (Y.presheaf.stalk D.genericPoint)
        (Y.presheaf.germ D.W D.genericPoint D.genericPoint_mem a)) = D.genericChartHom a
    rw [B.he_gen_O, D.genericStalkHom_germ]
  rw [← D.hW.fromSpecStalk_eq_fromSpecStalk D.hc_mem,
    ← D.hW.fromSpecStalk_eq_fromSpecStalk D.genericPoint_mem,
    IsAffineOpen.fromSpecStalk, IsAffineOpen.fromSpecStalk,
    ← Category.assoc _ _ D.hW.fromSpec, ← Category.assoc _ _ D.hW.fromSpec,
    ← Category.assoc (Spec.map (CommRingCat.ofHom (B.e_gen.toRingHom.comp _))) _ D.hW.fromSpec,
    hL, hR]

/-- Exact morphism compatibility into any open `U : Y.Opens`:
`puncturedGenericToClosed ≫ B.puncturedClosedMor = B.puncturedGenericMor`. -/
theorem puncturedGenericToClosed_comp_mor (hg : 2 ≤ Module.finrank ℚ F)
    [IsLocallyNoetherian Y] (D : FormalCuspChartData (F := F) O' toBase)
    [D.U.FiniteIndex] (hL_ne : D.L ≠ ⊥) (B : CompletedStalkHFracBundle D)
    (U : Y.Opens)
    (hbdry_c : ∀ y : Y, y ∉ U → y ⤳ D.c → y = D.c ∨ y = D.genericPoint)
    (hbdry_η : ∀ y : Y, y ∉ U → y ⤳ D.genericPoint → y = D.genericPoint) :
    puncturedGenericToClosed hg D hL_ne ≫ B.puncturedClosedMor hg hL_ne U hbdry_c =
      B.puncturedGenericMor U hbdry_η := by
  rw [← cancel_mono U.ι, Category.assoc, B.puncturedClosedMor_comp hg hL_ne U hbdry_c,
    B.puncturedGenericMor_comp U hbdry_η,
    ← Category.assoc (puncturedGenericToClosed hg D hL_ne),
    puncturedGenericToClosed_comp_ι hg D hL_ne, Category.assoc,
    specMap_iotaT_comp_fromSpecStalk D B]

/-- `puncturedGenericToClosed.appTop` intertwines `puncturedCuspGlobalRingHom` with `D.iotaT`. -/
theorem puncturedGenericToClosed_appTop_globalRingHom (hg : 2 ≤ Module.finrank ℚ F)
    (D : FormalCuspChartData (F := F) O' toBase) [D.U.FiniteIndex] (hL_ne : D.L ≠ ⊥) (t : D.T) :
    (puncturedGenericToClosed hg D hL_ne).appTop
        (puncturedCuspGlobalRingHom D.T (FormalRingQ0Lat.augIdeal O') t) =
      puncturedCuspGlobalRingHom D.TK (FormalRingQ0Lat.augIdeal (FractionRing O')) (D.iotaT t) := by
  have hc := congrArg (fun f : (formalPuncturedCusp D.TK
      (FormalRingQ0Lat.augIdeal (FractionRing O'))).toScheme ⟶ Spec (.of D.T) ↦
    f.appTop ((Scheme.ΓSpecIso (.of D.T)).inv t))
    (puncturedGenericToClosed_comp_ι hg D hL_ne)
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at hc
  refine hc.trans ?_
  exact congrArg (formalPuncturedCusp D.TK
      (FormalRingQ0Lat.augIdeal (FractionRing O'))).ι.appTop
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom D.iotaT)) t).symm

/-- `puncturedGenericToClosed.appTop` intertwines the Hartogs equivalences with `D.iotaT`. -/
theorem hartogs_puncturedGenericToClosed_appTop (hg : 2 ≤ Module.finrank ℚ F)
    (D : FormalCuspChartData (F := F) O' toBase) [D.U.FiniteIndex] (hL_ne : D.L ≠ ⊥)
    (x : Γ((formalPuncturedCusp D.T (FormalRingQ0Lat.augIdeal O')).toScheme, ⊤)) :
    letI : IsIntegrallyClosed D.T := isIntegrallyClosed_formalRingQ0Lat_of_dvr
    letI : IsIntegrallyClosed D.TK := isIntegrallyClosed_formalRingQ0Lat_of_field
    let e_cl := (puncturedCuspToSpecSections D.T (FormalRingQ0Lat.augIdeal O')).trans
      (formalPuncturedCusp_sectionsEquiv hg hL_ne O')
    let e_gen := (puncturedCuspToSpecSections D.TK
        (FormalRingQ0Lat.augIdeal (FractionRing O'))).trans
      (formalPuncturedCusp_sectionsEquiv hg hL_ne (FractionRing O'))
    e_gen ((puncturedGenericToClosed hg D hL_ne).appTop x) = D.iotaT (e_cl x) := by
  let _ : IsDomain D.T := isDomain_formalRingQ0Lat
  let _ : IsNoetherianRing D.T := isNoetherianRing_formalRingQ0Lat_of_ne_bot hg hL_ne O'
  let _ : IsIntegrallyClosed D.T := isIntegrallyClosed_formalRingQ0Lat_of_dvr
  let _ : IsDomain D.TK := isDomain_formalRingQ0Lat
  let _ : IsNoetherianRing D.TK :=
    isNoetherianRing_formalRingQ0Lat_of_ne_bot hg hL_ne (FractionRing O')
  let _ : IsIntegrallyClosed D.TK := isIntegrallyClosed_formalRingQ0Lat_of_field
  intro e_cl e_gen
  have hx : x = puncturedCuspGlobalRingHom D.T (FormalRingQ0Lat.augIdeal O') (e_cl x) :=
    e_cl.injective (hartogs_comp_puncturedCuspGlobalRingHom D.T (FormalRingQ0Lat.augIdeal O')
      (two_le_coheight_formalRingQ0Lat_augIdeal hg hL_ne) (e_cl x)).symm
  refine (congrArg (fun z ↦ e_gen ((puncturedGenericToClosed hg D hL_ne).appTop z)) hx).trans ?_
  rw [puncturedGenericToClosed_appTop_globalRingHom hg D hL_ne]
  exact hartogs_comp_puncturedCuspGlobalRingHom D.TK
    (FormalRingQ0Lat.augIdeal (FractionRing O'))
    (two_le_coheight_formalRingQ0Lat_augIdeal hg hL_ne) (D.iotaT (e_cl x))

end PuncturedGenToClosed

end Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary
