module

public import Lib.HilbertModularForms.Silliman.ConstTerm.Assembly.OrbitChartGlue
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.TrueCuspCharts
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.CompleteLocalDescent
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.Main
import Lib.HilbertModularForms.Silliman.ConstTerm.CodimFrame.CuspLocus
import Lib.HilbertModularForms.Silliman.ConstTerm.CodimFrame.Product
import TauCeti.AlgebraicGeometry.Morphisms.Contraction

/-!
# Open-Immersion `CompletedStalkHFracBundle` Transport and Generic Boundary Isolation

1. `adicCompletionRingEquivOfIso`, `stalkIsoOfOpenImmersionEq`, and
   `completedStalkHFracBundle_ofOpenImmersion`: transports `CompletedStalkHFracBundle D₁` across
   any open immersion `ι : Y₁ ⟶ Y₂` over `Spec O'`.
2. `completedStalkHFracBundle_trueCover_of_orbit`: applies open-immersion transport along
   `yTrueUnrι` and `(σY' (OC.cuspStepG c)).asIso.hom` from orbit Siegel charts to `OC.chart c`.
3. `isProper_levelCoverTrue`, `isLocallyNoetherian_levelCoverTrue`, `isClosedInFiber_yOrbUnrBase`,
   and `hbdry_η_of_trueCover`: proves `∀ y ∉ levelCoverTrueAbelianOpen U 𝔫,
   y ⤳ (OC.chart c).genericPoint → y = (OC.chart c).genericPoint` unconditionally.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Limits NumberField Over TauCeti
  TauCeti.AlgebraicGeometry TauCeti.Excellence TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open Lib.HilbertModularForms.Silliman.ConstTerm
open Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
open Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
open Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
open Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
open Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
open Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
open Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
open Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.Assembly

section OpenImmersionTransport

lemma ringEquiv_isLocalHom {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) :
    IsLocalHom e.toRingHom :=
  ⟨fun x hx ↦ by
    have h := hx.map e.symm.toRingHom
    change IsUnit (e.symm (e x)) at h
    rwa [e.symm_apply_apply] at h⟩

lemma map_maximalIdeal_le_of_ringEquiv {R S : Type} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) :
    (maximalIdeal R).map e.toRingHom ≤ maximalIdeal S :=
  Ideal.map_le_iff_le_comap.mpr fun x hx ↦ (mem_maximalIdeal _).mpr fun hu ↦
    (mem_maximalIdeal _).mp hx <| by
      have h := hu.map e.symm.toRingHom
      change IsUnit (e.symm (e x)) at h
      rwa [e.symm_apply_apply] at h

/-- `RingEquiv` on maximal-ideal adic completions induced by a `RingEquiv` of local rings. -/
def adicCompletionRingEquivOfIso {R S : Type} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) :
    AdicCompletion (maximalIdeal R) R ≃+* AdicCompletion (maximalIdeal S) S := by
  have hle : (maximalIdeal R).map e.toRingHom ≤ maximalIdeal S :=
    map_maximalIdeal_le_of_ringEquiv e
  have hle_inv : (maximalIdeal S).map e.symm.toRingHom ≤ maximalIdeal R :=
    map_maximalIdeal_le_of_ringEquiv e.symm
  let f_hat := adicCompletionLiftQuotHom (maximalIdeal R) (maximalIdeal S) e.toRingHom hle
  let g_hat := adicCompletionLiftQuotHom (maximalIdeal S) (maximalIdeal R) e.symm.toRingHom hle_inv
  have hgf : ∀ x, g_hat (f_hat x) = x := fun x ↦ by
    apply AdicCompletion.ext; intro k
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x.val k)
    have hf : (f_hat x).val k = Ideal.Quotient.mk _ (e r) :=
      adicCompletionLiftQuotHom_val _ _ e.toRingHom hle x k r hr.symm
    rw [adicCompletionLiftQuotHom_val _ _ e.symm.toRingHom hle_inv (f_hat x) k (e r) hf]
    have hrr : e.symm.toRingHom (e r) = r := e.symm_apply_apply r
    rw [hrr]
    exact hr
  have hfg : ∀ x, f_hat (g_hat x) = x := fun x ↦ by
    apply AdicCompletion.ext; intro k
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x.val k)
    have hg : (g_hat x).val k = Ideal.Quotient.mk _ (e.symm r) :=
      adicCompletionLiftQuotHom_val _ _ e.symm.toRingHom hle_inv x k r hr.symm
    rw [adicCompletionLiftQuotHom_val _ _ e.toRingHom hle (g_hat x) k (e.symm r) hg]
    have hrr : e.toRingHom (e.symm r) = r := e.apply_symm_apply r
    rw [hrr]
    exact hr
  exact
    { f_hat with
      invFun := g_hat
      left_inv := hgf
      right_inv := hfg }

/-- Stalk ring isomorphism `𝒪_{Y₂, p₂} ≃+* 𝒪_{Y₁, p₁}` for an open immersion `ι : Y₁ ⟶ Y₂`
and `p₂ = ι p₁`. -/
def stalkIsoOfOpenImmersionEq {Y₁ Y₂ : Scheme.{0}} (ι : Y₁ ⟶ Y₂) [IsOpenImmersion ι]
    {p₁ : Y₁} {p₂ : Y₂} (hpt : p₂ = ι p₁) :
    Y₂.presheaf.stalk p₂ ≃+* Y₁.presheaf.stalk p₁ := by
  subst hpt
  exact (asIso (ι.stalkMap p₁)).commRingCatIsoToRingEquiv

theorem stalkIsoOfOpenImmersionEq_germ {Y₁ Y₂ : Scheme.{0}} (ι : Y₁ ⟶ Y₂) [IsOpenImmersion ι]
    {p₁ : Y₁} {p₂ : Y₂} (hpt : p₂ = ι p₁) {W₂ : Y₂.Opens} {W₁ : Y₁.Opens}
    (hpre : ι ⁻¹ᵁ W₂ = W₁) (hm₁ : p₁ ∈ W₁) (hm₂ : p₂ ∈ W₂) (a : Γ(Y₂, W₂)) :
    stalkIsoOfOpenImmersionEq ι hpt (Y₂.presheaf.germ W₂ p₂ hm₂ a) =
      Y₁.presheaf.germ W₁ p₁ hm₁ ((ι.appLE W₂ W₁ hpre.ge).hom a) := by
  subst hpt
  have hg := Scheme.Hom.germ_stalkMap_apply ι W₂ p₁ hm₂ a
  have hres := (Y₁.presheaf.germ_res_apply (homOfLE hpre.ge) p₁ hm₁ (ι.app W₂ a)).symm
  exact hg.trans hres

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
  [IsAdicComplete (maximalIdeal O') O']

/-- Transports `CompletedStalkHFracBundle D₁` across `ι : Y₁ ⟶ Y₂` to `chartOfOpenImmersion D₁ ι hι`. -/
def completedStalkHFracBundle_ofOpenImmersion {Y₁ Y₂ : Scheme.{0}}
    {toBase₁ : Y₁ ⟶ Spec (.of O')} {toBase₂ : Y₂ ⟶ Spec (.of O')}
    (D₁ : FormalCuspChartData (F := F) O' toBase₁) (B₁ : CompletedStalkHFracBundle D₁)
    (ι : Y₁ ⟶ Y₂) [IsOpenImmersion ι] (hι : ι ≫ toBase₂ = toBase₁) :
    CompletedStalkHFracBundle (chartOfOpenImmersion D₁ ι hι) := by
  let D₂ := chartOfOpenImmersion D₁ ι hι
  let e_c : Y₂.presheaf.stalk D₂.c ≃+* Y₁.presheaf.stalk D₁.c :=
    stalkIsoOfOpenImmersionEq ι (chartOfOpenImmersion_c D₁ ι hι)
  let _ : IsLocalHom e_c.toRingHom := ringEquiv_isLocalHom e_c
  let e_cl₂ : AdicCompletion (maximalIdeal (Y₂.presheaf.stalk D₂.c))
      (Y₂.presheaf.stalk D₂.c) ≃+* D₂.T :=
    (adicCompletionRingEquivOfIso e_c).trans B₁.e_cl
  have he_cl_lift₂ : e_cl₂.toRingHom = formalRingQ0LatAdicLiftHom D₂.ψ := by
    have hcomp := formalRingQ0LatAdicLiftHom_comp_liftQuot e_c.toRingHom
      (map_maximalIdeal_le_of_ringEquiv e_c) D₁.ψ
    have h1 : e_cl₂.toRingHom =
        (formalRingQ0LatAdicLiftHom D₁.ψ).comp (adicCompletionRingEquivOfIso e_c).toRingHom :=
      congrArg (fun f : AdicCompletion (maximalIdeal (Y₁.presheaf.stalk D₁.c))
          (Y₁.presheaf.stalk D₁.c) →+* D₁.T ↦
        f.comp (adicCompletionRingEquivOfIso e_c).toRingHom) B₁.he_cl_lift
    exact h1.trans hcomp.symm
  have hη : D₂.genericPoint = ι D₁.genericPoint :=
    congrArg (fun f : Spec (.of O') ⟶ Y₂ ↦ f D₁.genericBasePoint)
      (chartOfOpenImmersion_section D₁ ι hι)
  let e_η : Y₂.presheaf.stalk D₂.genericPoint ≃+* Y₁.presheaf.stalk D₁.genericPoint :=
    stalkIsoOfOpenImmersionEq ι hη
  let _ : IsLocalHom e_η.toRingHom := ringEquiv_isLocalHom e_η
  have hgenStalk : D₁.genericStalkHom.comp e_η.toRingHom = D₂.genericStalkHom := by
    let M_η := (D₂.hW.primeIdealOf ⟨D₂.genericPoint, D₂.genericPoint_mem⟩).asIdeal.primeCompl
    let _ : Algebra Γ(Y₂, D₂.W) (Y₂.presheaf.stalk D₂.genericPoint) :=
      (Y₂.presheaf.germ D₂.W D₂.genericPoint D₂.genericPoint_mem).hom.toAlgebra
    have _ : IsLocalization M_η (Y₂.presheaf.stalk D₂.genericPoint) :=
      D₂.hW.isLocalization_stalk ⟨D₂.genericPoint, D₂.genericPoint_mem⟩
    refine IsLocalization.ringHom_ext M_η (RingHom.ext fun a ↦ ?_)
    have hpre : ι ⁻¹ᵁ D₂.W = D₁.W := openImmersion_preimage_opensRange ι D₁.hW
    change D₁.genericStalkHom (e_η (Y₂.presheaf.germ D₂.W D₂.genericPoint D₂.genericPoint_mem a)) =
      D₂.genericStalkHom (Y₂.presheaf.germ D₂.W D₂.genericPoint D₂.genericPoint_mem a)
    rw [stalkIsoOfOpenImmersionEq_germ ι hη hpre D₁.genericPoint_mem D₂.genericPoint_mem a,
      D₁.genericStalkHom_germ, D₂.genericStalkHom_germ]
    rfl
  let e_gen₂ : AdicCompletion (maximalIdeal (Y₂.presheaf.stalk D₂.genericPoint))
      (Y₂.presheaf.stalk D₂.genericPoint) ≃+* D₂.TK :=
    (adicCompletionRingEquivOfIso e_η).trans B₁.e_gen
  have he_gen_lift₂ : e_gen₂.toRingHom = D₂.genericAdicLiftHom := by
    let _ := isAdicComplete_maximalIdeal_of_field (FractionRing O')
    have hcomp := formalRingQ0LatAdicLiftHom_comp_liftQuot e_η.toRingHom
      (map_maximalIdeal_le_of_ringEquiv e_η) D₁.genericStalkHom
    have h1 : e_gen₂.toRingHom =
        D₁.genericAdicLiftHom.comp (adicCompletionRingEquivOfIso e_η).toRingHom :=
      congrArg (fun f : AdicCompletion (maximalIdeal (Y₁.presheaf.stalk D₁.genericPoint))
          (Y₁.presheaf.stalk D₁.genericPoint) →+* D₁.TK ↦
        f.comp (adicCompletionRingEquivOfIso e_η).toRingHom) B₁.he_gen_lift
    have h2 : D₁.genericAdicLiftHom.comp (adicCompletionRingEquivOfIso e_η).toRingHom =
        formalRingQ0LatAdicLiftHom (D₁.genericStalkHom.comp e_η.toRingHom) := hcomp.symm
    have h3 : formalRingQ0LatAdicLiftHom (D₁.genericStalkHom.comp e_η.toRingHom) =
        D₂.genericAdicLiftHom := by
      congr 1
    exact h1.trans (h2.trans h3)
  refine
    { e_cl := e_cl₂
      he_cl_lift := he_cl_lift₂
      e_gen := e_gen₂
      he_gen_lift := he_gen_lift₂
      he_gen_O := fun r ↦ ?_
      he_gen_const := fun o ↦ ?_ }
  · change e_gen₂.toRingHom _ = _
    rw [he_gen_lift₂, FormalCuspChartData.genericAdicLiftHom, formalRingQ0LatAdicLiftHomOfField,
      formalRingQ0LatAdicLiftHom_of]
  · change e_gen₂.toRingHom _ = _
    rw [he_gen_lift₂, FormalCuspChartData.genericAdicLiftHom, formalRingQ0LatAdicLiftHomOfField,
      formalRingQ0LatAdicLiftHom_of, D₂.genericStalkHom_germ, D₂.genericChartHom_base]

end OpenImmersionTransport

section TrueCoverTransportAndBoundary

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

theorem isProper_levelCoverTrue (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) : IsProper (levelCoverTrue U 𝔫).sY' := by
  rw [← (levelCoverTrue U 𝔫).hf_over]
  exact MorphismProperty.comp_mem @IsProper _ _ inferInstance
    (isProper_proj_toSpecCoeff (levelCoverTrue U 𝔫).E.O' (levelCoverTrue U 𝔫).σ)

theorem isLocallyNoetherian_levelCoverTrue (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) : IsLocallyNoetherian (levelCoverTrue U 𝔫).Y' := by
  have : IsProper (levelCoverTrue U 𝔫).sY' := isProper_levelCoverTrue U 𝔫
  exact LocallyOfFiniteType.isLocallyNoetherian (levelCoverTrue U 𝔫).sY'

/-- Transports per-orbit `CompletedStalkHFracBundle (OC.chartOrb q)` to `OC.chart c` on
`levelCoverTrue U 𝔫`. -/
def completedStalkHFracBundle_trueCover_of_orbit
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰} {M_key : ℕ}
    {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q)
    (B_orb : ∀ q : Quotient (cuspDiaSetoid p 𝔫), CompletedStalkHFracBundle (OC.chartOrb q))
    (c : CuspPUnramFin p 𝔫) :
    CompletedStalkHFracBundle (OC.chart c) :=
  letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  letI : IsOpenImmersion (yTrueUnrι U 𝔫 (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧)) :=
    isOpenImmersion_yTrueUnrι U 𝔫 (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧)
  let B₁ := completedStalkHFracBundle_ofOpenImmersion (OC.chartOrb ⟦c⟧) (B_orb ⟦c⟧)
    (yTrueUnrι U 𝔫 (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧))
    (yTrueUnrι_base U 𝔫 (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧))
  completedStalkHFracBundle_ofOpenImmersion
    (chartOfYOrbUnr U 𝔫 (OC.orbIdx ⟦c⟧) (OC.compQ ⟦c⟧) (OC.chartOrb ⟦c⟧)) B₁
    ((levelCoverTrue U 𝔫).σY' (OC.cuspStepG c)).asIso.hom
    ((levelCoverTrue U 𝔫).hσY'_over (OC.cuspStepG c))

private lemma specializes_of_isOpenEmbedding {X Y : Scheme.{0}} (ι : X ⟶ Y) [IsOpenImmersion ι]
    {x₁ x₂ : X} (h : ι x₁ ⤳ ι x₂) : x₁ ⤳ x₂ := by
  rw [specializes_iff_forall_open]
  intro U hU hx₂
  have hmem := h.mem_open (ι.isOpenEmbedding.isOpen_iff_image_isOpen.mp hU) ⟨x₂, hx₂, rfl⟩
  obtain ⟨x, hxU, hxeq⟩ := hmem
  exact ι.isOpenEmbedding.injective hxeq ▸ hxU

private theorem isClosedInFiber_yOrbUnrBase (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫) {y₀ : yOrbUnr U 𝔫 o}
    (hy₀ : yOrbUnrToGlobal U 𝔫 o y₀ ∉ yOrbAbelianOpenμ U.G 𝔫 (orbitBaseClass 𝔫 o)) :
    IsClosedInFiber (yOrbUnrBase U 𝔫 o) y₀ := by
  let _ : IsDedekindDomain U.G.OGlob := U.G.isDedekindDomain_OGlob
  let c₀ := orbitBaseClass 𝔫 o
  let T := orbitBaseTarget U.G 𝔫 c₀
  let x := yOrbUnrToGlobal U 𝔫 o y₀
  have _ : ∀ j : OrbitG0 U.G 𝔫 c₀ × OrbitQ 𝔫, IsSeparated (T j).hom := fun j ↦
    have : IsProper (U.G.C0_aug (orbitClass 𝔫 c₀ j.2)).scheme.hom := isProper_rmAugNullClosure _
    inferInstance
  have hx_cusp := forall_mem_cuspLocus_of_not_mem_yOrbAbelianOpenOfField U.G 𝔫 c₀
    (orbitFieldDataμ U.G 𝔫 c₀) hy₀
  choose W ι hι hint hmem using fun j ↦
    finiteClosedCovered_rmAugCuspLocus (U.G.C0_aug (orbitClass 𝔫 c₀ j.2))
      (yOrbFactorμ U.G 𝔫 c₀ j x) (hx_cusp j)
  have hι_prop : ∀ j, IsProper (piFactor T ι j).hom := fun j ↦ by
    have : IsProper (T j).hom := isProper_rmAugNullClosure _
    have : IsProper (ι j) := inferInstance
    change IsProper (ι j ≫ (T j).hom)
    infer_instance
  have hW_prop : IsProper (∏ᶜ piFactor T ι).hom :=
    have : MorphismProperty.ContainsIdentities @IsProper.{0} := ⟨fun _ ↦ inferInstance⟩
    prop_pi_hom @IsProper (piFactor T ι) hι_prop
  have hW : IsIntegralHom (∏ᶜ piFactor T ι).hom :=
    have : MorphismProperty.ContainsIdentities @IsIntegralHom.{0} := ⟨fun _ ↦ inferInstance⟩
    prop_pi_hom @IsIntegralHom (piFactor T ι) fun j ↦ hint j
  have hT : IsSeparated (∏ᶜ T).hom :=
    have : MorphismProperty.ContainsIdentities @IsSeparated.{0} := ⟨fun _ ↦ inferInstance⟩
    prop_pi_hom @IsSeparated T fun j ↦ inferInstance
  let Ψ_prod := (piFactorMap T ι).left
  have hw := Over.w (piFactorMap T ι)
  have : UniversallyClosed (Ψ_prod ≫ (∏ᶜ T).hom) := by rw [hw]; exact inferInstance
  have : UniversallyClosed Ψ_prod := UniversallyClosed.of_comp_of_isSeparated Ψ_prod (∏ᶜ T).hom
  let Φ := yOrbToProdμ U.G 𝔫 c₀
  have _ : IsFinite Φ := isFinite_yOrbToProdμ U.G 𝔫 c₀
  let W₁ := pullback Φ Ψ_prod
  let Ψ₁ : W₁ ⟶ yOrbμ U.G 𝔫 c₀ := pullback.fst Φ Ψ_prod
  have _ : UniversallyClosed Ψ₁ := inferInstance
  have hΦ_base : Φ ≫ (∏ᶜ T).hom = yOrbBaseμ U.G 𝔫 c₀ := by
    change yOrbToProdOfField U.G 𝔫 c₀ (orbitFieldDataμ U.G 𝔫 c₀) ≫ _ = _
    rw [yOrbToProdOfField, Category.assoc, Over.w]; rfl
  have hΨ₁_int : IsIntegralHom (Ψ₁ ≫ yOrbBaseμ U.G 𝔫 c₀) := by
    have hpb := (IsPullback.of_hasPullback Φ Ψ_prod)
    have : IsIntegralHom (pullback.snd Φ Ψ_prod) := inferInstance
    rw [← hΦ_base, ← Category.assoc, hpb.w, Category.assoc, hw]
    exact MorphismProperty.comp_mem @IsIntegralHom _ _ inferInstance hW
  have hx_range : x ∈ Set.range Ψ₁ := by
    rw [Scheme.Pullback.range_fst]
    exact mem_range_piMap T ι fun j ↦ by
      rw [← Scheme.Hom.comp_apply, yOrbToProdOfField_π]; exact hmem j
  let W₂ := pullback (yOrbUnrToGlobal U 𝔫 o) Ψ₁
  let Ψ₂ : W₂ ⟶ yOrbUnr U 𝔫 o := pullback.fst (yOrbUnrToGlobal U 𝔫 o) Ψ₁
  have _ : UniversallyClosed Ψ₂ := inferInstance
  have hpb_all := (IsPullback.of_hasPullback (yOrbUnrToGlobal U 𝔫 o) Ψ₁).flip.paste_vert
    (IsPullback.of_hasPullback (yOrbBaseμ U.G 𝔫 c₀) (gUnr U))
  have _ : IsIntegralHom (Ψ₂ ≫ yOrbUnrBase U 𝔫 o) :=
    MorphismProperty.of_isPullback (P := @IsIntegralHom) hpb_all hΨ₁_int
  have hy₀_range : y₀ ∈ Set.range Ψ₂ := by
    rw [Scheme.Pullback.range_fst]; exact hx_range
  exact isClosedInFiber_of_mem_range (yOrbUnrBase U 𝔫 o) Ψ₂ hy₀_range

/-- **Unconditional generic-point boundary isolation `hbdry_η`** on `levelCoverTrue U 𝔫`. -/
theorem hbdry_η_of_trueCover {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {M_key : ℕ} {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q) (c : CuspPUnramFin p 𝔫)
    (y : (levelCoverTrue U 𝔫).Y') (hy_nU : y ∉ levelCoverTrueAbelianOpen U 𝔫)
    (hsp : y ⤳ (OC.chart c).genericPoint) :
    y = (OC.chart c).genericPoint := by
  let o := OC.orbIdx ⟦c⟧
  let q₀ := OC.compQ ⟦c⟧
  let g := OC.cuspStepG c
  let _ : IsOpenImmersion (yTrueUnrι U 𝔫 o q₀) := isOpenImmersion_yTrueUnrι U 𝔫 o q₀
  let ι_c : yOrbUnr U 𝔫 o ⟶ (levelCoverTrue U 𝔫).Y' :=
    yTrueUnrι U 𝔫 o q₀ ≫ ((levelCoverTrue U 𝔫).σY' g).asIso.hom
  have hsec_eq : (OC.chart c).section_ = (OC.chartOrb ⟦c⟧).section_ ≫ ι_c := by
    change (OC.toS7OrbitCuspChartData.chart c).section_ = _
    rw [OC.toS7OrbitCuspChartData.chart_section c]
    change (chartOfYOrbUnr U 𝔫 o q₀ (OC.chartOrb ⟦c⟧)).section_ ≫ _ = _
    rw [chartOfYOrbUnr_section]; rfl
  let η₀ := (OC.chartOrb ⟦c⟧).genericPoint
  have hη_eq : (OC.chart c).genericPoint = ι_c η₀ :=
    congrArg (fun f : Spec (.of U.S.OUnr) ⟶ (levelCoverTrue U 𝔫).Y' ↦
      f (genericPoint (Spec (.of U.S.OUnr)))) hsec_eq
  have hy_mem_open : y ∈ ι_c.opensRange :=
    hsp.mem_open ι_c.opensRange.isOpen ⟨η₀, hη_eq.symm⟩
  obtain ⟨y₀, hy₀_eq⟩ := hy_mem_open
  have hsp₀ : y₀ ⤳ η₀ :=
    specializes_of_isOpenEmbedding ι_c (hy₀_eq.symm ▸ hη_eq ▸ hsp)
  have hy₀_nU : yOrbUnrToGlobal U 𝔫 o y₀ ∉ yOrbAbelianOpenμ U.G 𝔫 (orbitBaseClass 𝔫 o) := by
    intro hmem
    have h1 : yTrueUnrι U 𝔫 o q₀ y₀ ∈ levelCoverTrueAbelianOpen U 𝔫 := by
      change levelCoverTrueToGlobal U 𝔫 (yTrueUnrι U 𝔫 o q₀ y₀) ∈ yTrueAbelianOpenμ U.G 𝔫
      rw [← Scheme.Hom.comp_apply, yTrueUnrι_toGlobal, Scheme.Hom.comp_apply]
      exact (mem_yTrueAbelianOpenOfField_comp U.G 𝔫 (orbitFieldFamμ U.G 𝔫) o q₀ _).mpr hmem
    have h2 : ι_c y₀ ∈ levelCoverTrueAbelianOpen U 𝔫 :=
      ((isInvariant_levelCoverTrueAbelianOpen U 𝔫).apply_mem_iff g).mpr h1
    exact hy_nU (hy₀_eq ▸ h2)
  have hbase_η : yOrbUnrBase U 𝔫 o η₀ = genericPoint (Spec (.of U.S.OUnr)) := by
    change ((OC.chartOrb ⟦c⟧).section_ ≫ yOrbUnrBase U 𝔫 o) _ = _
    rw [(OC.chartOrb ⟦c⟧).section_over]; rfl
  have hbase_y₀ : yOrbUnrBase U 𝔫 o y₀ = yOrbUnrBase U 𝔫 o η₀ := by
    have hsp_b : yOrbUnrBase U 𝔫 o y₀ ⤳ genericPoint (Spec (.of U.S.OUnr)) :=
      hbase_η ▸ hsp₀.map (yOrbUnrBase U 𝔫 o).continuous
    let _ : IsDomain U.S.OUnr := (levelCoverTrue U 𝔫).E.isDomain
    have hbot : (genericPoint (Spec (.of U.S.OUnr))).asIdeal = ⊥ :=
      (congrArg PrimeSpectrum.asIdeal (genericPoint_eq_bot_of_affine (CommRingCat.of U.S.OUnr))).trans
        (show (⊥ : PrimeSpectrum U.S.OUnr).asIdeal = ⊥ from rfl)
    have hle : (yOrbUnrBase U 𝔫 o y₀).asIdeal ≤ (⊥ : Ideal U.S.OUnr) :=
      hbot ▸ (PrimeSpectrum.le_iff_specializes _ _).mpr hsp_b
    exact (PrimeSpectrum.ext (le_bot_iff.mp hle |>.trans hbot.symm)).trans hbase_η.symm
  have hη_eq_y₀ := isClosedInFiber_yOrbUnrBase U 𝔫 o hy₀_nU η₀ hsp₀ hbase_y₀.symm
  exact hy₀_eq.symm.trans ((congrArg ι_c hη_eq_y₀.symm).trans hη_eq.symm)

end TrueCoverTransportAndBoundary

end Lib.HilbertModularForms.Silliman.ConstTerm.Assembly
