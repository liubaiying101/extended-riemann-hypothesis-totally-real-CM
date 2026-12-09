module

public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.CompletedStalkEquiv
public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction.ClosedAndGenericIso
public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction.GenericPointData
import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.FormalRingQ0LatFullRank
import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction.CompletedLocIso
import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction.EvalKerMap
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.HaveI

/-!
# Punctured Formal Spectrum Compatibility at Closed & Generic Points (`PuncturedCompat`)

Builds `ι_z : (formalPuncturedCusp T I_aug).toScheme ⟶ U.toScheme` and `hι_z` from
`D : FormalCuspChartData O' toBase` and `e : Ô_{Y, z} ≃+* T`, and connects directly to
`adicCompletion_codimTwoPushforward_equiv_formalPunctured` (`CompletedStalkEquiv`) at BOTH
the closed cusp point `D.c` and the generic boundary point `D.genericPoint`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing NumberField Order
open TauCeti TauCeti.AlgebraicGeometry TauCeti.Excellence
open Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction

section PuncturedCompat

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem fromSpecStalk_injective_of_mem_affine {Y : Scheme.{0}} {W : Y.Opens}
    (hW : IsAffineOpen W) {z : Y} (hz : z ∈ W) :
    Function.Injective (Y.fromSpecStalk z) := by
  rw [← hW.fromSpecStalk_eq_fromSpecStalk hz, IsAffineOpen.fromSpecStalk, Scheme.Hom.comp_base]
  change Function.Injective (hW.fromSpec.base ∘ (Spec.map (Y.presheaf.germ W z hz)).base)
  refine Function.Injective.comp hW.isOpenImmersion_fromSpec.base_open.injective ?_
  let _ : Algebra Γ(Y, W) (Y.presheaf.stalk z) := (Y.presheaf.germ W z hz).hom.toAlgebra
  have _ : IsLocalization (hW.primeIdealOf ⟨z, hz⟩).asIdeal.primeCompl (Y.presheaf.stalk z) :=
    hW.isLocalization_stalk ⟨z, hz⟩
  exact PrimeSpectrum.localization_comap_injective (R := Γ(Y, W)) (Y.presheaf.stalk z)
    (hW.primeIdealOf ⟨z, hz⟩).asIdeal.primeCompl

theorem fromSpecStalk_closedPoint_eq_of_mem_affine {Y : Scheme.{0}} {W : Y.Opens}
    (hW : IsAffineOpen W) {z : Y} (hz : z ∈ W) :
    Y.fromSpecStalk z (closedPoint (Y.presheaf.stalk z)) = z := by
  rw [← hW.fromSpecStalk_eq_fromSpecStalk hz, IsAffineOpen.fromSpecStalk]
  change hW.fromSpec (Spec.map (Y.presheaf.germ W z hz) (closedPoint (Y.presheaf.stalk z))) = z
  rw [← hW.primeIdealOf_eq_map_closedPoint ⟨z, hz⟩, hW.fromSpec_primeIdealOf ⟨z, hz⟩]

theorem fromSpecStalk_evalKer_eq {O' : Type} [CommRing O'] [IsDomain O']
    [IsDiscreteValuationRing O'] [IsAdicComplete (maximalIdeal O') O']
    {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O')} (D : FormalCuspChartData (F := F) O' toBase) :
    let _ : (RingHom.ker D.evalStalkHom).IsPrime := by
      change ((⊥ : Ideal O').comap D.evalStalkHom).IsPrime; infer_instance
    Y.fromSpecStalk D.c ⟨RingHom.ker D.evalStalkHom, inferInstance⟩ = D.genericPoint := by
  intro _
  rw [← D.hW.fromSpecStalk_eq_fromSpecStalk D.hc_mem, IsAffineOpen.fromSpecStalk]
  change D.hW.fromSpec (Spec.map (Y.presheaf.germ D.W D.c D.hc_mem)
    ⟨RingHom.ker D.evalStalkHom, inferInstance⟩) = D.genericPoint
  have hp : Spec.map (Y.presheaf.germ D.W D.c D.hc_mem)
      (⟨RingHom.ker D.evalStalkHom, inferInstance⟩ : PrimeSpectrum (Y.presheaf.stalk D.c)) =
      D.hW.primeIdealOf ⟨D.genericPoint, D.genericPoint_mem⟩ := by
    rw [D.genericPrimeIdeal_eq]
    refine PrimeSpectrum.ext (Ideal.ext fun a ↦ ?_)
    change a ∈ (RingHom.ker D.evalStalkHom).comap (Y.presheaf.germ D.W D.c D.hc_mem).hom ↔
      a ∈ RingHom.ker D.evalHom
    rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker, D.evalStalkHom_germ]
  rw [hp, D.hW.fromSpec_primeIdealOf ⟨D.genericPoint, D.genericPoint_mem⟩]

section ClosedPointCompat

variable {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
  [IsAdicComplete (maximalIdeal O') O'] {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O')}

theorem formalPuncturedCusp_landsIn_closed (hg : 2 ≤ Module.finrank ℚ F)
    [IsLocallyNoetherian Y] (D : FormalCuspChartData (F := F) O' toBase)
    [D.U.FiniteIndex] (hL_ne : D.L ≠ ⊥)
    (U : Y.Opens)
    (hbdry_c : ∀ y : Y, y ∉ U → y ⤳ D.c → y = D.c ∨ y = D.genericPoint)
    (e_c : AdicCompletion (maximalIdeal (Y.presheaf.stalk D.c)) (Y.presheaf.stalk D.c) ≃+* D.T)
    (he_c : ∀ r : Y.presheaf.stalk D.c,
      e_c (AdicCompletion.of (maximalIdeal (Y.presheaf.stalk D.c)) (Y.presheaf.stalk D.c) r) =
        D.ψ r) :
    let I_aug := FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi) (hL_hi := D.hL)
      (U := D.U) (hU := D.hU) (hUL := D.hUL) O'
    let f_c := Spec.map (CommRingCat.ofHom (e_c.toRingHom.comp
      (algebraMap (Y.presheaf.stalk D.c)
        (AdicCompletion (maximalIdeal (Y.presheaf.stalk D.c)) (Y.presheaf.stalk D.c))))) ≫
      Y.fromSpecStalk D.c
    Set.range ((formalPuncturedCusp D.T I_aug).ι ≫ f_c) ⊆ Set.range U.ι := by
  intro I_aug f_c y hy
  obtain ⟨x, hx⟩ := hy
  let R_c := Y.presheaf.stalk D.c
  let R_hat := AdicCompletion (maximalIdeal R_c) R_c
  let ι_c : R_c →+* R_hat := algebraMap R_c R_hat
  let _ : IsLocalRing D.T := isLocalRing_formalRingQ0Lat
  have _ : IsNoetherianRing D.T := isNoetherianRing_formalRingQ0Lat_of_ne_bot hg hL_ne O'
  have _ : IsNoetherianRing R_hat := isNoetherianRing_of_ringEquiv D.T e_c.symm
  have _ : IsLocalRing R_hat :=
    TauCeti.AdicCompletion.isLocalRing_of_le le_rfl (IsNoetherian.noetherian _)
  have hmax_hat : maximalIdeal R_hat = (maximalIdeal R_c).map ι_c :=
    TauCeti.AdicCompletion.maximalIdeal_eq_map_of_le le_rfl (IsNoetherian.noetherian _)
  by_contra hnotU
  have hy_nU : f_c ((formalPuncturedCusp D.T I_aug).ι x) ∉ U := by
    intro hmem
    refine hnotU ⟨⟨_, hmem⟩, ?_⟩
    exact (Scheme.Hom.comp_apply _ _ x).trans hx
  have hspec_x : (formalPuncturedCusp D.T I_aug).ι x ⤳ closedPoint D.T :=
    IsLocalRing.specializes_closedPoint _
  have hloc_comp : IsLocalHom (e_c.toRingHom.comp ι_c) := by
    refine ⟨fun r hr ↦ ?_⟩
    have hr1 : IsUnit (e_c (ι_c r)) := hr
    rw [show ι_c r = AdicCompletion.of (maximalIdeal R_c) R_c r from rfl, he_c] at hr1
    exact D.instLocal.map_nonunit r hr1
  have hf_closed : f_c (closedPoint D.T) = D.c := by
    dsimp only [f_c]
    change Y.fromSpecStalk D.c (PrimeSpectrum.comap (e_c.toRingHom.comp ι_c)
      (closedPoint D.T)) = D.c
    rw [IsLocalRing.comap_closedPoint (e_c.toRingHom.comp ι_c),
      fromSpecStalk_closedPoint_eq_of_mem_affine D.hW D.hc_mem]
  have hy_spec : f_c ((formalPuncturedCusp D.T I_aug).ι x) ⤳ D.c :=
    hf_closed ▸ hspec_x.map f_c.continuous
  have hx_not_aug : ¬ I_aug ≤ ((formalPuncturedCusp D.T I_aug).ι x).asIdeal :=
    (mem_formalPuncturedCusp_iff).mp x.2
  rcases hbdry_c _ hy_nU hy_spec with hy_c | hy_η
  · have hq : Spec.map (CommRingCat.ofHom (e_c.toRingHom.comp ι_c))
        ((formalPuncturedCusp D.T I_aug).ι x) = closedPoint R_c := by
      apply fromSpecStalk_injective_of_mem_affine D.hW D.hc_mem
      rw [fromSpecStalk_closedPoint_eq_of_mem_affine D.hW D.hc_mem]
      exact hy_c
    have hmax_comap : maximalIdeal R_c =
        ((formalPuncturedCusp D.T I_aug).ι x).asIdeal.comap (e_c.toRingHom.comp ι_c) :=
      (congrArg PrimeSpectrum.asIdeal hq).symm
    have hmax_map : (maximalIdeal R_hat).map e_c.toRingHom = maximalIdeal D.T := by
      apply le_antisymm
      · refine Ideal.map_le_iff_le_comap.mpr fun y hy ↦ (mem_maximalIdeal _).mpr fun hu ↦
          (mem_maximalIdeal _).mp hy (show IsUnit y from
            e_c.symm_apply_apply y ▸ hu.map e_c.symm.toRingHom)
      · intro t ht
        rw [show t = e_c (e_c.symm t) from (e_c.apply_symm_apply t).symm]
        exact Ideal.mem_map_of_mem _ ((mem_maximalIdeal _).mpr fun hu ↦
          (mem_maximalIdeal _).mp ht (show IsUnit t from
            e_c.apply_symm_apply t ▸ hu.map e_c.toRingHom))
    have hI_le : I_aug ≤ ((formalPuncturedCusp D.T I_aug).ι x).asIdeal := by
      have haug_max : I_aug ≤ maximalIdeal D.T := le_maximalIdeal
        (isPrime_augIdeal_of_isDomain O').ne_top
      refine haug_max.trans ?_
      rw [← hmax_map, hmax_hat, Ideal.map_map]
      exact Ideal.map_le_iff_le_comap.mpr hmax_comap.le
    exact hx_not_aug hI_le
  · have _ : (RingHom.ker D.evalStalkHom).IsPrime := by
      change ((⊥ : Ideal O').comap D.evalStalkHom).IsPrime; infer_instance
    have hq : Spec.map (CommRingCat.ofHom (e_c.toRingHom.comp ι_c))
        ((formalPuncturedCusp D.T I_aug).ι x) =
        ⟨RingHom.ker D.evalStalkHom, inferInstance⟩ := by
      apply fromSpecStalk_injective_of_mem_affine D.hW D.hc_mem
      rw [fromSpecStalk_evalKer_eq]
      exact hy_η
    have hker_comap : RingHom.ker D.evalStalkHom =
        ((formalPuncturedCusp D.T I_aug).ι x).asIdeal.comap (e_c.toRingHom.comp ι_c) :=
      (congrArg PrimeSpectrum.asIdeal hq).symm
    have hker_map := evalStalkHom_ker_map_completion_eq hg D hL_ne e_c he_c
    have hI_le : I_aug ≤ ((formalPuncturedCusp D.T I_aug).ι x).asIdeal := by
      have h_eq : I_aug = (I_aug.comap e_c.toRingHom).map e_c.toRingHom := by
        apply le_antisymm
        · intro t ht
          rw [show t = e_c (e_c.symm t) from (e_c.apply_symm_apply t).symm]
          exact Ideal.mem_map_of_mem _ (by change e_c (e_c.symm t) ∈ I_aug; simpa using ht)
        · exact Ideal.map_comap_le
      conv_lhs => rw [h_eq, ← hker_map, Ideal.map_map]
      exact Ideal.map_le_iff_le_comap.mpr hker_comap.le
    exact hx_not_aug hI_le

/-- Punctured formal spectrum morphism `ι_c : (formalPuncturedCusp D.T I_aug).toScheme ⟶ U.toScheme`
at the closed cusp point `D.c`. -/
def puncturedCuspMorClosed (hg : 2 ≤ Module.finrank ℚ F) [IsLocallyNoetherian Y]
    (D : FormalCuspChartData (F := F) O' toBase) [D.U.FiniteIndex] (hL_ne : D.L ≠ ⊥)
    (U : Y.Opens)
    (hbdry_c : ∀ y : Y, y ∉ U → y ⤳ D.c → y = D.c ∨ y = D.genericPoint)
    (e_c : AdicCompletion (maximalIdeal (Y.presheaf.stalk D.c)) (Y.presheaf.stalk D.c) ≃+* D.T)
    (he_c : ∀ r : Y.presheaf.stalk D.c,
      e_c (AdicCompletion.of (maximalIdeal (Y.presheaf.stalk D.c)) (Y.presheaf.stalk D.c) r) =
        D.ψ r) :
    (formalPuncturedCusp D.T (FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi)
      (hL_hi := D.hL) (U := D.U) (hU := D.hU) (hUL := D.hUL) O')).toScheme ⟶ U.toScheme :=
  IsOpenImmersion.lift U.ι
    ((formalPuncturedCusp D.T (FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi)
      (hL_hi := D.hL) (U := D.U) (hU := D.hU) (hUL := D.hUL) O')).ι ≫
      Spec.map (CommRingCat.ofHom (e_c.toRingHom.comp
        (algebraMap (Y.presheaf.stalk D.c)
          (AdicCompletion (maximalIdeal (Y.presheaf.stalk D.c)) (Y.presheaf.stalk D.c))))) ≫
      Y.fromSpecStalk D.c)
    (formalPuncturedCusp_landsIn_closed hg D hL_ne U hbdry_c e_c he_c)

theorem puncturedCuspMorClosed_comp (hg : 2 ≤ Module.finrank ℚ F) [IsLocallyNoetherian Y]
    (D : FormalCuspChartData (F := F) O' toBase) [D.U.FiniteIndex] (hL_ne : D.L ≠ ⊥)
    (U : Y.Opens)
    (hbdry_c : ∀ y : Y, y ∉ U → y ⤳ D.c → y = D.c ∨ y = D.genericPoint)
    (e_c : AdicCompletion (maximalIdeal (Y.presheaf.stalk D.c)) (Y.presheaf.stalk D.c) ≃+* D.T)
    (he_c : ∀ r : Y.presheaf.stalk D.c,
      e_c (AdicCompletion.of (maximalIdeal (Y.presheaf.stalk D.c)) (Y.presheaf.stalk D.c) r) =
        D.ψ r) :
    puncturedCuspMorClosed hg D hL_ne U hbdry_c e_c he_c ≫ U.ι =
      (formalPuncturedCusp D.T (FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi)
        (hL_hi := D.hL) (U := D.U) (hU := D.hU) (hUL := D.hUL) O')).ι ≫
        Spec.map (CommRingCat.ofHom (e_c.toRingHom.comp
          (algebraMap (Y.presheaf.stalk D.c)
            (AdicCompletion (maximalIdeal (Y.presheaf.stalk D.c)) (Y.presheaf.stalk D.c))))) ≫
        Y.fromSpecStalk D.c :=
  IsOpenImmersion.lift_fac U.ι _
    (formalPuncturedCusp_landsIn_closed hg D hL_ne U hbdry_c e_c he_c)

/-- Closed-point completed-stalk reflexive pushforward equivalence (`WP1(E)` + `WP4(E)`). -/
def completedStalkPushforwardEquivClosed (hg : 2 ≤ Module.finrank ℚ F)
    [IsLocallyNoetherian Y] [IsNormalScheme Y] [AlgebraicGeometry.IsIntegral Y]
    (D : FormalCuspChartData (F := F) O' toBase) [D.U.FiniteIndex] (hL_ne : D.L ≠ ⊥)
    (U : Y.Opens) (hU_ne : (U : Set Y).Nonempty)
    (hcodim : ∀ x ∉ U, 2 ≤ Order.coheight x)
    (hbdry_c : ∀ y : Y, y ∉ U → y ⤳ D.c → y = D.c ∨ y = D.genericPoint)
    (ℱ : InvertibleSheaf U.toScheme) (hc_nU : D.c ∉ U) [IsGRing (Y.presheaf.stalk D.c)]
    (e_c : AdicCompletion (maximalIdeal (Y.presheaf.stalk D.c)) (Y.presheaf.stalk D.c) ≃+* D.T)
    (he_c : ∀ r : Y.presheaf.stalk D.c,
      e_c (AdicCompletion.of (maximalIdeal (Y.presheaf.stalk D.c)) (Y.presheaf.stalk D.c) r) =
        D.ψ r) :
    let ι_c := puncturedCuspMorClosed hg D hL_ne U hbdry_c e_c he_c
    letI : Module D.T (AdicCompletion (maximalIdeal (Y.presheaf.stalk D.c))
        (((Scheme.Modules.pushforward U.ι).obj ℱ.obj).presheaf.stalk D.c)) :=
      Module.compHom _ e_c.symm.toRingHom
    letI : (formalPuncturedCusp D.T (FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi)
        (hL_hi := D.hL) (U := D.U) (hU := D.hU) (hUL := D.hUL) O')).toScheme.Over (Spec (.of D.T)) :=
      ⟨(formalPuncturedCusp _ _).ι⟩
    AdicCompletion (maximalIdeal (Y.presheaf.stalk D.c))
        (((Scheme.Modules.pushforward U.ι).obj ℱ.obj).presheaf.stalk D.c) ≃ₗ[D.T]
      Γ(((InvertibleSheaf.pullback ι_c).obj ℱ).obj, ⊤) :=
  adicCompletion_codimTwoPushforward_equiv_formalPunctured hg hL_ne O' U hU_ne hcodim ℱ D.c hc_nU
    e_c (puncturedCuspMorClosed hg D hL_ne U hbdry_c e_c he_c)
    (puncturedCuspMorClosed_comp hg D hL_ne U hbdry_c e_c he_c)

end ClosedPointCompat

section GenericPointCompat

variable {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
  [IsAdicComplete (maximalIdeal O') O'] {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O')}

theorem formalPuncturedCusp_landsIn_generic
    [IsLocallyNoetherian Y] (D : FormalCuspChartData (F := F) O' toBase) (U : Y.Opens)
    (hbdry_η : ∀ y : Y, y ∉ U → y ⤳ D.genericPoint → y = D.genericPoint)
    (e_η : AdicCompletion (maximalIdeal (Y.presheaf.stalk D.genericPoint))
        (Y.presheaf.stalk D.genericPoint) ≃+* D.TK) :
    let I_augK := FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi) (hL_hi := D.hL)
      (U := D.U) (hU := D.hU) (hUL := D.hUL) (FractionRing O')
    let f_η := Spec.map (CommRingCat.ofHom (e_η.toRingHom.comp
      (algebraMap (Y.presheaf.stalk D.genericPoint)
        (AdicCompletion (maximalIdeal (Y.presheaf.stalk D.genericPoint))
          (Y.presheaf.stalk D.genericPoint))))) ≫
      Y.fromSpecStalk D.genericPoint
    Set.range ((formalPuncturedCusp D.TK I_augK).ι ≫ f_η) ⊆ Set.range U.ι := by
  intro I_augK f_η y hy
  obtain ⟨x, hx⟩ := hy
  let R_η := Y.presheaf.stalk D.genericPoint
  let R_hat := AdicCompletion (maximalIdeal R_η) R_η
  let ι_η : R_η →+* R_hat := algebraMap R_η R_hat
  let _ : IsLocalRing D.TK := isLocalRing_formalRingQ0Lat
  have _ : IsLocalRing R_hat :=
    TauCeti.AdicCompletion.isLocalRing_of_le le_rfl (IsNoetherian.noetherian _)
  have hmax_hat : maximalIdeal R_hat = (maximalIdeal R_η).map ι_η :=
    TauCeti.AdicCompletion.maximalIdeal_eq_map_of_le le_rfl (IsNoetherian.noetherian _)
  by_contra hnotU
  have hy_nU : f_η ((formalPuncturedCusp D.TK I_augK).ι x) ∉ U := by
    intro hmem
    refine hnotU ⟨⟨_, hmem⟩, ?_⟩
    exact (Scheme.Hom.comp_apply _ _ x).trans hx
  have hmax_map : (maximalIdeal R_hat).map e_η.toRingHom = maximalIdeal D.TK := by
    apply le_antisymm
    · refine Ideal.map_le_iff_le_comap.mpr fun y hy ↦ (mem_maximalIdeal _).mpr fun hu ↦
        (mem_maximalIdeal _).mp hy (show IsUnit y from
          e_η.symm_apply_apply y ▸ hu.map e_η.symm.toRingHom)
    · intro t ht
      rw [show t = e_η (e_η.symm t) from (e_η.apply_symm_apply t).symm]
      exact Ideal.mem_map_of_mem _ ((mem_maximalIdeal _).mpr fun hu ↦
        (mem_maximalIdeal _).mp ht (show IsUnit t from
          e_η.apply_symm_apply t ▸ hu.map e_η.toRingHom))
  have hloc_comp : IsLocalHom (e_η.toRingHom.comp ι_η) := by
    refine ⟨fun r hr ↦ ?_⟩
    by_contra hnu
    have hm : ι_η r ∈ maximalIdeal R_hat := hmax_hat ▸ Ideal.mem_map_of_mem _ ((mem_maximalIdeal _).mpr hnu)
    have hm2 : e_η.toRingHom (ι_η r) ∈ maximalIdeal D.TK := hmax_map ▸ Ideal.mem_map_of_mem _ hm
    exact (mem_maximalIdeal _).mp hm2 hr
  have hf_closed : f_η (closedPoint D.TK) = D.genericPoint := by
    dsimp only [f_η]
    change Y.fromSpecStalk D.genericPoint (PrimeSpectrum.comap (e_η.toRingHom.comp ι_η)
      (closedPoint D.TK)) = D.genericPoint
    rw [IsLocalRing.comap_closedPoint (e_η.toRingHom.comp ι_η),
      fromSpecStalk_closedPoint_eq_of_mem_affine D.hW D.genericPoint_mem]
  have hy_spec : f_η ((formalPuncturedCusp D.TK I_augK).ι x) ⤳ D.genericPoint :=
    hf_closed ▸ (IsLocalRing.specializes_closedPoint _).map f_η.continuous
  have hy_η : f_η ((formalPuncturedCusp D.TK I_augK).ι x) = D.genericPoint :=
    hbdry_η _ hy_nU hy_spec
  have hq : Spec.map (CommRingCat.ofHom (e_η.toRingHom.comp ι_η))
      ((formalPuncturedCusp D.TK I_augK).ι x) = closedPoint R_η := by
    apply fromSpecStalk_injective_of_mem_affine D.hW D.genericPoint_mem
    rw [fromSpecStalk_closedPoint_eq_of_mem_affine D.hW D.genericPoint_mem]
    exact hy_η
  have hmax_comap : maximalIdeal R_η =
      ((formalPuncturedCusp D.TK I_augK).ι x).asIdeal.comap (e_η.toRingHom.comp ι_η) :=
    (congrArg PrimeSpectrum.asIdeal hq).symm
  have hI_le : I_augK ≤ ((formalPuncturedCusp D.TK I_augK).ι x).asIdeal := by
    conv_lhs =>
      rw [show I_augK = FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi) (hL_hi := D.hL)
          (U := D.U) (hU := D.hU) (hUL := D.hUL) (FractionRing O') from rfl,
        ← maximalIdeal_formalRingQ0Lat_field_eq_augIdeal (FractionRing O'), ← hmax_map, hmax_hat,
        Ideal.map_map]
    exact Ideal.map_le_iff_le_comap.mpr hmax_comap.le
  exact ((mem_formalPuncturedCusp_iff).mp x.2) hI_le

/-- Punctured formal spectrum morphism
`ι_η : (formalPuncturedCusp D.TK I_augK).toScheme ⟶ U.toScheme` at `D.genericPoint`. -/
def puncturedCuspMorGeneric [IsLocallyNoetherian Y]
    (D : FormalCuspChartData (F := F) O' toBase) (U : Y.Opens)
    (hbdry_η : ∀ y : Y, y ∉ U → y ⤳ D.genericPoint → y = D.genericPoint)
    (e_η : AdicCompletion (maximalIdeal (Y.presheaf.stalk D.genericPoint))
        (Y.presheaf.stalk D.genericPoint) ≃+* D.TK) :
    (formalPuncturedCusp D.TK (FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi)
      (hL_hi := D.hL) (U := D.U) (hU := D.hU) (hUL := D.hUL) (FractionRing O'))).toScheme ⟶
      U.toScheme :=
  IsOpenImmersion.lift U.ι
    ((formalPuncturedCusp D.TK (FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi)
      (hL_hi := D.hL) (U := D.U) (hU := D.hU) (hUL := D.hUL) (FractionRing O'))).ι ≫
      Spec.map (CommRingCat.ofHom (e_η.toRingHom.comp
        (algebraMap (Y.presheaf.stalk D.genericPoint)
          (AdicCompletion (maximalIdeal (Y.presheaf.stalk D.genericPoint))
            (Y.presheaf.stalk D.genericPoint))))) ≫
      Y.fromSpecStalk D.genericPoint)
    (formalPuncturedCusp_landsIn_generic D U hbdry_η e_η)

theorem puncturedCuspMorGeneric_comp [IsLocallyNoetherian Y]
    (D : FormalCuspChartData (F := F) O' toBase) (U : Y.Opens)
    (hbdry_η : ∀ y : Y, y ∉ U → y ⤳ D.genericPoint → y = D.genericPoint)
    (e_η : AdicCompletion (maximalIdeal (Y.presheaf.stalk D.genericPoint))
        (Y.presheaf.stalk D.genericPoint) ≃+* D.TK) :
    puncturedCuspMorGeneric D U hbdry_η e_η ≫ U.ι =
      (formalPuncturedCusp D.TK (FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi)
        (hL_hi := D.hL) (U := D.U) (hU := D.hU) (hUL := D.hUL) (FractionRing O'))).ι ≫
        Spec.map (CommRingCat.ofHom (e_η.toRingHom.comp
          (algebraMap (Y.presheaf.stalk D.genericPoint)
            (AdicCompletion (maximalIdeal (Y.presheaf.stalk D.genericPoint))
              (Y.presheaf.stalk D.genericPoint))))) ≫
        Y.fromSpecStalk D.genericPoint :=
  IsOpenImmersion.lift_fac U.ι _ (formalPuncturedCusp_landsIn_generic D U hbdry_η e_η)

/-- Generic-point completed-stalk reflexive pushforward equivalence (`WP1(E)` + `WP4(E)`). -/
def completedStalkPushforwardEquivGeneric (hg : 2 ≤ Module.finrank ℚ F)
    [IsLocallyNoetherian Y] [IsNormalScheme Y] [AlgebraicGeometry.IsIntegral Y]
    (D : FormalCuspChartData (F := F) O' toBase) [D.U.FiniteIndex] (hL_ne : D.L ≠ ⊥)
    (U : Y.Opens) (hU_ne : (U : Set Y).Nonempty)
    (hcodim : ∀ x ∉ U, 2 ≤ Order.coheight x)
    (hbdry_η : ∀ y : Y, y ∉ U → y ⤳ D.genericPoint → y = D.genericPoint)
    (ℱ : InvertibleSheaf U.toScheme) (hη_nU : D.genericPoint ∉ U)
    [IsGRing (Y.presheaf.stalk D.genericPoint)]
    (e_η : AdicCompletion (maximalIdeal (Y.presheaf.stalk D.genericPoint))
        (Y.presheaf.stalk D.genericPoint) ≃+* D.TK) :
    let ι_η := puncturedCuspMorGeneric D U hbdry_η e_η
    letI : Module D.TK (AdicCompletion (maximalIdeal (Y.presheaf.stalk D.genericPoint))
        (((Scheme.Modules.pushforward U.ι).obj ℱ.obj).presheaf.stalk D.genericPoint)) :=
      Module.compHom _ e_η.symm.toRingHom
    letI : (formalPuncturedCusp D.TK (FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi)
        (hL_hi := D.hL) (U := D.U) (hU := D.hU) (hUL := D.hUL) (FractionRing O'))).toScheme.Over
          (Spec (.of D.TK)) :=
      ⟨(formalPuncturedCusp _ _).ι⟩
    AdicCompletion (maximalIdeal (Y.presheaf.stalk D.genericPoint))
        (((Scheme.Modules.pushforward U.ι).obj ℱ.obj).presheaf.stalk D.genericPoint) ≃ₗ[D.TK]
      Γ(((InvertibleSheaf.pullback ι_η).obj ℱ).obj, ⊤) :=
  adicCompletion_codimTwoPushforward_equiv_formalPunctured hg hL_ne (FractionRing O') U hU_ne
    hcodim ℱ D.genericPoint hη_nU e_η (puncturedCuspMorGeneric D U hbdry_η e_η)
    (puncturedCuspMorGeneric_comp D U hbdry_η e_η)

end GenericPointCompat

end PuncturedCompat

end Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
