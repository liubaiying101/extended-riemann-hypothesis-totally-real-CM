module

public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.FormalCuspChartTransfer
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI

/-!
# Formal Cusp-Chart Transport Along Open Immersions and Automorphisms (`CuspMap`)

Provides clean, reusable transport primitives for `FormalCuspChartData`:
1. `formalRingQ0LatAdicLiftHom_comp_liftQuot`: functoriality of `formalRingQ0LatAdicLiftHom` along
   local ring homomorphisms without any Noetherian hypothesis.
2. `chartOfOpenImmersion`: transports a `FormalCuspChartData` along ANY open immersion
   `ι : Y₁ ⟶ Y₂` over `Spec O` (covering coproduct component inclusions `Sigma.ι`, scheme
   isomorphisms, and group automorphisms `α : Aut Y`), with `section_ = D.section_ ≫ ι`,
   `c = ι D.c`, and exact stalk Krull-dimension preservation.
3. `chartOfAut`: specialization of `chartOfOpenImmersion` to `α : Aut Y`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Limits NumberField
  TauCeti TauCeti.AlgebraicGeometry TauCeti.Excellence
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap

section AdicLiftFunctoriality

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Functoriality of `formalRingQ0LatAdicLiftHom` along any local ring homomorphism `st : R₁ →+* R₂`
(NO Noetherian assumption required). -/
theorem formalRingQ0LatAdicLiftHom_comp_liftQuot
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {R₁ R₂ O : Type} [CommRing R₁] [IsLocalRing R₁] [CommRing R₂] [IsLocalRing R₂]
    [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]
    (st : R₁ →+* R₂) [IsLocalHom st]
    (hle : (maximalIdeal R₁).map st ≤ maximalIdeal R₂)
    (ψ : R₂ →+* FormalRingQ0Lat L M_hi hL_hi U hU hUL O) [IsLocalHom ψ] :
    haveI : IsLocalHom (ψ.comp st) := RingHom.isLocalHom_comp ψ st
    formalRingQ0LatAdicLiftHom (ψ.comp st) =
      (formalRingQ0LatAdicLiftHom ψ).comp
        (adicCompletionLiftQuotHom (maximalIdeal R₁) (maximalIdeal R₂) st hle) := by
  let _ := isAdicComplete_maximalIdeal_mvPowerSeries
    (σ := Fin (Fintype.card (InfinitePlace F))) (O := O)
  let B : DualPosBasis M_hi := (exists_dualPosBasis M_hi).some
  let f_hat := adicCompletionLiftQuotHom (maximalIdeal R₁) (maximalIdeal R₂) st hle
  apply RingHom.ext; intro x
  apply Subtype.ext; apply Subtype.ext; apply FormalQSeries.ext; funext ν
  change MvPowerSeries.coeff (B.natCoord ν.1) (adicCompletionLiftHom _ _ _ _ x) =
    MvPowerSeries.coeff (B.natCoord ν.1) (adicCompletionLiftHom _ _ _ _ (f_hat x))
  congr 1
  refine (IsHausdorff.eq_iff_smodEq
    (I := maximalIdeal (MvPowerSeries (Fin (Fintype.card (InfinitePlace F))) O))).mpr fun k ↦ ?_
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq_zero_iff_mem, map_sub,
    sub_eq_zero]
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x.val k)
  have hfx : (f_hat x).val k = Ideal.Quotient.mk _ (st r) :=
    adicCompletionLiftQuotHom_val _ _ st hle x k r hr.symm
  simp only [adicCompletionLiftHom, IsAdicComplete.mk_liftRingHom, RingHom.comp_apply]
  have hval1 : AdicCompletion.evalₐ (maximalIdeal R₁) k x = Ideal.Quotient.mk _ r := by
    rw [← AdicCompletion.factor_eval_eq_evalₐ _ _ (by simp), AdicCompletion.eval_apply, ← hr]
    rfl
  have hval2 : AdicCompletion.evalₐ (maximalIdeal R₂) k (f_hat x) = Ideal.Quotient.mk _ (st r) := by
    rw [← AdicCompletion.factor_eval_eq_evalₐ _ _ (by simp), AdicCompletion.eval_apply, hfx]
    rfl
  change Ideal.quotientMap _ _ _ (AdicCompletion.evalₐ (maximalIdeal R₁) k x) =
    Ideal.quotientMap _ _ _ (AdicCompletion.evalₐ (maximalIdeal R₂) k (f_hat x))
  rw [hval1, hval2]
  rfl

end AdicLiftFunctoriality

section OpenImmersionTransport

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O]

theorem openImmersion_preimage_opensRange {Y₁ Y₂ : Scheme.{0}} (ι : Y₁ ⟶ Y₂)
    [IsOpenImmersion ι] {W : Y₁.Opens} (hW : IsAffineOpen W) :
    ι ⁻¹ᵁ (hW.fromSpec ≫ ι).opensRange = W := by
  ext x
  change ι x ∈ Set.range (hW.fromSpec ≫ ι) ↔ x ∈ (W : Set Y₁)
  rw [← hW.range_fromSpec]
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p, ι.isOpenEmbedding.injective hp⟩
  · rintro ⟨p, rfl⟩
    exact ⟨p, rfl⟩

theorem openImmersion_appLE_injective {Y₁ Y₂ : Scheme.{0}} (ι : Y₁ ⟶ Y₂)
    [IsOpenImmersion ι] {W : Y₁.Opens} (hW : IsAffineOpen W) :
    let W₂ := (hW.fromSpec ≫ ι).opensRange
    Function.Injective (ι.appLE W₂ W (openImmersion_preimage_opensRange ι hW).ge).hom := by
  intro W₂
  have hW₂ : IsAffineOpen W₂ := isAffineOpen_opensRange (hW.fromSpec ≫ ι)
  have hspec : Spec.map (ι.appLE W₂ W (openImmersion_preimage_opensRange ι hW).ge) ≫ hW₂.fromSpec =
      hW.fromSpec ≫ ι :=
    hW₂.SpecMap_appLE_fromSpec ι hW (openImmersion_preimage_opensRange ι hW).ge
  have hrange : Set.range hW₂.fromSpec = Set.range (hW.fromSpec ≫ ι) := by
    rw [hW₂.range_fromSpec]; rfl
  let e : Spec Γ(Y₂, W₂) ≅ Spec Γ(Y₁, W) :=
    IsOpenImmersion.isoOfRangeEq hW₂.fromSpec (hW.fromSpec ≫ ι) hrange
  have he_hom : e.inv ≫ hW₂.fromSpec = hW.fromSpec ≫ ι :=
    IsOpenImmersion.isoOfRangeEq_inv_fac _ _ hrange
  have hmap_eq : Spec.map (ι.appLE W₂ W (openImmersion_preimage_opensRange ι hW).ge) = e.inv :=
    (cancel_mono hW₂.fromSpec).mp (hspec.trans he_hom.symm)
  let g : Γ(Y₁, W) ⟶ Γ(Y₂, W₂) := Spec.preimage e.hom
  have hg_comp : ι.appLE W₂ W (openImmersion_preimage_opensRange ι hW).ge ≫ g = 𝟙 Γ(Y₂, W₂) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_id, hmap_eq, Spec.map_preimage, e.hom_inv_id]
  intro a b hab
  have h1 := congrArg g.hom hab
  have ha := ConcreteCategory.congr_hom hg_comp a
  have hb := ConcreteCategory.congr_hom hg_comp b
  exact ha.symm.trans (h1.trans hb)

/-- Transport a `FormalCuspChartData` along ANY open immersion `ι : Y₁ ⟶ Y₂` over `Spec O`
(covering coproduct inclusions, scheme isomorphisms, and automorphisms uniformly). -/
def chartOfOpenImmersion {Y₁ Y₂ : Scheme.{0}}
    {toBase₁ : Y₁ ⟶ Spec (.of O)} {toBase₂ : Y₂ ⟶ Spec (.of O)}
    (D : FormalCuspChartData (F := F) O toBase₁)
    (ι : Y₁ ⟶ Y₂) [IsOpenImmersion ι] (hι_over : ι ≫ toBase₂ = toBase₁) :
    FormalCuspChartData (F := F) O toBase₂ := by
  let W₂ : Y₂.Opens := (D.hW.fromSpec ≫ ι).opensRange
  have hW₂ : IsAffineOpen W₂ := isAffineOpen_opensRange (D.hW.fromSpec ≫ ι)
  have hpre : ι ⁻¹ᵁ W₂ = D.W := openImmersion_preimage_opensRange ι D.hW
  let fW : Γ(Y₂, W₂) →+* Γ(Y₁, D.W) := (ι.appLE W₂ D.W hpre.ge).hom
  have hfW_inj : Function.Injective fW := openImmersion_appLE_injective ι D.hW
  let φ₂ : Γ(Y₂, W₂) →+* D.T := D.φ.comp fW
  have hφ₂_inj : Function.Injective φ₂ := D.hφ_inj.comp hfW_inj
  have hφ₂_base (o : O) : φ₂ (openBaseRingHom toBase₂ W₂ o) = FormalRingQ0Lat.constHom O o := by
    change D.φ (fW (openBaseRingHom toBase₂ W₂ o)) = _
    have hmap : Spec.map (CommRingCat.ofHom (fW.comp (openBaseRingHom toBase₂ W₂))) =
        Spec.map (CommRingCat.ofHom (openBaseRingHom toBase₁ D.W)) := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, specMap_openBaseRingHom toBase₂ hW₂,
        specMap_openBaseRingHom toBase₁ D.hW, ← Category.assoc,
        show CommRingCat.ofHom fW = ι.appLE W₂ D.W hpre.ge from rfl,
        hW₂.SpecMap_appLE_fromSpec ι D.hW hpre.ge, Category.assoc, hι_over]
    have hcomp := CommRingCat.hom_ext_iff.mp (Spec.map_injective hmap)
    rw [show fW (openBaseRingHom toBase₂ W₂ o) = openBaseRingHom toBase₁ D.W o from
      RingHom.congr_fun hcomp o]
    exact D.hφ_base o
  let c₂ : Y₂ := ι D.c
  have hc₂_mem : c₂ ∈ W₂ := by
    obtain ⟨p, hp⟩ := D.hW.range_fromSpec.ge D.hc_mem
    exact ⟨p, congrArg ι hp⟩
  let st : Y₂.presheaf.stalk c₂ →+* Y₁.presheaf.stalk D.c := (ι.stalkMap D.c).hom
  let st_inv : Y₁.presheaf.stalk D.c →+* Y₂.presheaf.stalk c₂ := (inv (ι.stalkMap D.c)).hom
  have hst_inv_comp : st.comp st_inv = RingHom.id _ :=
    CommRingCat.hom_ext_iff.mp (IsIso.inv_hom_id (ι.stalkMap D.c))
  have hst_comp_inv : st_inv.comp st = RingHom.id _ :=
    CommRingCat.hom_ext_iff.mp (IsIso.hom_inv_id (ι.stalkMap D.c))
  have hst_inj : Function.Injective st := (ConcreteCategory.bijective_of_isIso (ι.stalkMap D.c)).1
  have _ : IsLocalHom st := inferInstance
  have _ : IsLocalHom st_inv := ⟨fun r hr ↦ by
    have h := hr.map st
    rwa [← RingHom.comp_apply, hst_inv_comp, RingHom.id_apply] at h⟩
  let ψ₂ : Y₂.presheaf.stalk c₂ →+* D.T := D.ψ.comp st
  have _ : IsLocalHom ψ₂ := RingHom.isLocalHom_comp D.ψ st
  have hψ₂_inj : Function.Injective ψ₂ := D.hψ_inj.comp hst_inj
  have hψ₂_germ (a : Γ(Y₂, W₂)) : ψ₂ (Y₂.presheaf.germ W₂ c₂ hc₂_mem a) = φ₂ a := by
    change D.ψ (ι.stalkMap D.c (Y₂.presheaf.germ W₂ (ι D.c) hc₂_mem a)) = D.φ (fW a)
    have hg := Scheme.Hom.germ_stalkMap_apply ι W₂ D.c hc₂_mem a
    have hres : Y₁.presheaf.germ (ι ⁻¹ᵁ W₂) D.c hc₂_mem (ι.app W₂ a) =
        Y₁.presheaf.germ D.W D.c D.hc_mem (fW a) :=
      (Y₁.presheaf.germ_res_apply (homOfLE hpre.ge) D.c D.hc_mem (ι.app W₂ a)).symm
    rw [hg, hres, D.hψ_germ]
  have hϖ₂ (o : O) :
      ψ₂ (Y₂.presheaf.germ ⊤ c₂ trivial (toBase₂.appTop ((Scheme.ΓSpecIso (.of O)).inv o))) =
        FormalRingQ0Lat.constHom O o := by
    have hres_top : Y₂.presheaf.germ ⊤ c₂ trivial (toBase₂.appTop ((Scheme.ΓSpecIso (.of O)).inv o)) =
        Y₂.presheaf.germ W₂ c₂ hc₂_mem (openBaseRingHom toBase₂ W₂ o) :=
      (Y₂.presheaf.germ_res_apply (homOfLE (le_top : W₂ ≤ ⊤)) c₂ hc₂_mem
        (toBase₂.appTop ((Scheme.ΓSpecIso (.of O)).inv o))).symm
    rw [hres_top, hψ₂_germ, hφ₂_base]
  have hle_st : (maximalIdeal (Y₂.presheaf.stalk c₂)).map st ≤ maximalIdeal (Y₁.presheaf.stalk D.c) :=
    Ideal.map_le_iff_le_comap.mpr fun x hx ↦
      (mem_maximalIdeal _).mpr fun hu ↦ (mem_maximalIdeal _).mp hx (isUnit_of_map_unit st x hu)
  have hle_inv : (maximalIdeal (Y₁.presheaf.stalk D.c)).map st_inv ≤
      maximalIdeal (Y₂.presheaf.stalk c₂) :=
    Ideal.map_le_iff_le_comap.mpr fun x hx ↦
      (mem_maximalIdeal _).mpr fun hu ↦ (mem_maximalIdeal _).mp hx (isUnit_of_map_unit st_inv x hu)
  let f_hat := adicCompletionLiftQuotHom (maximalIdeal (Y₂.presheaf.stalk c₂))
    (maximalIdeal (Y₁.presheaf.stalk D.c)) st hle_st
  let g_hat := adicCompletionLiftQuotHom (maximalIdeal (Y₁.presheaf.stalk D.c))
    (maximalIdeal (Y₂.presheaf.stalk c₂)) st_inv hle_inv
  have hfg : ∀ x, f_hat (g_hat x) = x := fun x ↦ by
    apply AdicCompletion.ext; intro k
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x.val k)
    have hg : (g_hat x).val k = Ideal.Quotient.mk _ (st_inv r) :=
      adicCompletionLiftQuotHom_val _ _ st_inv hle_inv x k r hr.symm
    rw [adicCompletionLiftQuotHom_val _ _ st hle_st (g_hat x) k (st_inv r) hg]
    have hrr : st (st_inv r) = r := RingHom.congr_fun hst_inv_comp r
    rw [hrr]
    exact hr
  have hgf : ∀ x, g_hat (f_hat x) = x := fun x ↦ by
    apply AdicCompletion.ext; intro k
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x.val k)
    have hf : (f_hat x).val k = Ideal.Quotient.mk _ (st r) :=
      adicCompletionLiftQuotHom_val _ _ st hle_st x k r hr.symm
    rw [adicCompletionLiftQuotHom_val _ _ st_inv hle_inv (f_hat x) k (st r) hf]
    have hrr : st_inv (st r) = r := RingHom.congr_fun hst_comp_inv r
    rw [hrr]
    exact hr
  have hcomp_hat : formalRingQ0LatAdicLiftHom ψ₂ =
      (formalRingQ0LatAdicLiftHom D.ψ).comp f_hat :=
    formalRingQ0LatAdicLiftHom_comp_liftQuot st hle_st D.ψ
  have hint₂ : (formalRingQ0LatAdicLiftHom ψ₂).IsIntegral := fun y ↦ by
    obtain ⟨q, hqm, hqe⟩ := D.hint y
    refine ⟨q.map g_hat, hqm.map g_hat, ?_⟩
    rw [Polynomial.eval₂_map, hcomp_hat]
    have hcomp_id : ((formalRingQ0LatAdicLiftHom D.ψ).comp f_hat).comp g_hat =
        formalRingQ0LatAdicLiftHom D.ψ := RingHom.ext fun z ↦ by
      simp only [RingHom.comp_apply, hfg]
    rwa [hcomp_id]
  have hinj₂ : Function.Injective (formalRingQ0LatAdicLiftHom ψ₂) := by
    rw [hcomp_hat]
    exact D.hinj.comp (Function.LeftInverse.injective hgf)
  exact ⟨D.L, D.M_hi, D.hL, D.U, D.hU, D.hUL, W₂, hW₂, φ₂, hφ₂_inj, hφ₂_base, c₂, hc₂_mem,
    ψ₂, hψ₂_inj, hψ₂_germ, hϖ₂, hint₂, hinj₂⟩

theorem chartOfOpenImmersion_c {Y₁ Y₂ : Scheme.{0}}
    {toBase₁ : Y₁ ⟶ Spec (.of O)} {toBase₂ : Y₂ ⟶ Spec (.of O)}
    (D : FormalCuspChartData (F := F) O toBase₁)
    (ι : Y₁ ⟶ Y₂) [IsOpenImmersion ι] (hι_over : ι ≫ toBase₂ = toBase₁) :
    (chartOfOpenImmersion D ι hι_over).c = ι D.c := rfl

theorem chartOfOpenImmersion_section {Y₁ Y₂ : Scheme.{0}}
    {toBase₁ : Y₁ ⟶ Spec (.of O)} {toBase₂ : Y₂ ⟶ Spec (.of O)}
    (D : FormalCuspChartData (F := F) O toBase₁)
    (ι : Y₁ ⟶ Y₂) [IsOpenImmersion ι] (hι_over : ι ≫ toBase₂ = toBase₁) :
    (chartOfOpenImmersion D ι hι_over).section_ = D.section_ ≫ ι := by
  dsimp only [FormalCuspChartData.section_, chartOfOpenImmersion, FormalCuspChartData.evalHom]
  have hpre : ι ⁻¹ᵁ (D.hW.fromSpec ≫ ι).opensRange = D.W :=
    openImmersion_preimage_opensRange ι D.hW
  have hW₂ : IsAffineOpen (D.hW.fromSpec ≫ ι).opensRange :=
    isAffineOpen_opensRange (D.hW.fromSpec ≫ ι)
  have hcomp : ((FormalRingQ0Lat.constCoeffHom O).comp
      (D.φ.comp (ι.appLE _ D.W hpre.ge).hom)) =
      ((FormalRingQ0Lat.constCoeffHom O).comp D.φ).comp (ι.appLE _ D.W hpre.ge).hom := rfl
  rw [hcomp, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  have hspec := hW₂.SpecMap_appLE_fromSpec ι D.hW hpre.ge
  rw [show CommRingCat.ofHom (ι.appLE _ D.W hpre.ge).hom = ι.appLE _ D.W hpre.ge from rfl, hspec,
    Category.assoc]

theorem ringKrullDim_stalk_chartOfOpenImmersion {Y₁ Y₂ : Scheme.{0}}
    {toBase₁ : Y₁ ⟶ Spec (.of O)} {toBase₂ : Y₂ ⟶ Spec (.of O)}
    (D : FormalCuspChartData (F := F) O toBase₁)
    (ι : Y₁ ⟶ Y₂) [IsOpenImmersion ι] (hι_over : ι ≫ toBase₂ = toBase₁) :
    ringKrullDim (Y₂.presheaf.stalk (chartOfOpenImmersion D ι hι_over).c) =
      ringKrullDim (Y₁.presheaf.stalk D.c) :=
  ringKrullDim_eq_of_ringEquiv (asIso (ι.stalkMap D.c)).commRingCatIsoToRingEquiv

/-- Transport a `FormalCuspChartData` along an automorphism `α : Aut Y` over `Spec O`, giving
`(chartOfAut D α hα).section_ = D.section_ ≫ α.asIso.hom` and `(chartOfAut D α hα).c = α.asIso.hom D.c`. -/
def chartOfAut {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O)}
    (D : FormalCuspChartData (F := F) O toBase) (α : Aut Y) (hα : α.asIso.hom ≫ toBase = toBase) :
    FormalCuspChartData (F := F) O toBase :=
  chartOfOpenImmersion D α.asIso.hom hα

theorem chartOfAut_c {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O)}
    (D : FormalCuspChartData (F := F) O toBase) (α : Aut Y) (hα : α.asIso.hom ≫ toBase = toBase) :
    (chartOfAut D α hα).c = α.asIso.hom D.c := rfl

theorem chartOfAut_section {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O)}
    (D : FormalCuspChartData (F := F) O toBase) (α : Aut Y) (hα : α.asIso.hom ≫ toBase = toBase) :
    (chartOfAut D α hα).section_ = D.section_ ≫ α.asIso.hom :=
  chartOfOpenImmersion_section D α.asIso.hom hα

end OpenImmersionTransport

end Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
