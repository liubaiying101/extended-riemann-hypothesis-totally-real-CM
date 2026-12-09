module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.UnramifiedOrbitCover
public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.FormalCuspChartTransfer
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.ChartOrb
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.FiniteSet
import Mathlib.Tactic.Ext

/-!
# Common Affine Opens and Section Equality on `yOrbUnr` (`CommonAffine`)

1. `exists_isAffineOpen_mem_two_yOrbUnr`: any two points of `yOrbUnr U 𝔫 o` lie in a common
   affine open `V` (via `orbitBaseProjMap` and `exists_isAffineOpen_superset_of_isAffineHom_proj`).
2. `section_appLE_eq_evalStalkHom`: on any open `U ∋ D.c`, the pullback along `D.section_` agrees
   with `D.evalStalkHom ∘ germ`.
3. `section_comp_eq_of_stalk_eval_eq`: if `D.evalStalkHom` agrees on `σ.app V a` and `a` for every
   `a ∈ Γ(Y, V)` on an affine open `V ∋ σ D.c, D.c`, then `D.section_ ≫ σ = D.section_`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsLocalRing Limits NumberField Over
  TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

section CommonAffine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Any two points of `yOrbUnr U 𝔫 o` lie in a common affine open. -/
theorem exists_isAffineOpen_mem_two_yOrbUnr (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫) (y₁ y₂ : yOrbUnr U 𝔫 o) :
    ∃ V : (yOrbUnr U 𝔫 o).Opens, IsAffineOpen V ∧ y₁ ∈ V ∧ y₂ ∈ V := by
  let c₀ := orbitBaseClass 𝔫 o
  let _ := MvPolynomial.gradedAlgebra (σ := OrbitBaseSegreCoord U.G 𝔫 c₀) (R := U.G.OGlob)
  let f : yOrbUnr U 𝔫 o ⟶
      Proj (MvPolynomial.homogeneousSubmodule (OrbitBaseSegreCoord U.G 𝔫 c₀) U.G.OGlob) :=
    yOrbUnrToGlobal U 𝔫 o ≫ yOrbToBaseμ U.G 𝔫 c₀ ≫ orbitBaseProjMap U.G 𝔫 c₀
  have : IsAffineHom (yOrbUnrToGlobal U 𝔫 o) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback (yOrbBaseμ U.G 𝔫 c₀) (gUnr U)).flip
      (inferInstance : IsAffineHom (gUnr U))
  have : IsFinite (yOrbToBaseμ U.G 𝔫 c₀) := isFinite_yOrbToBaseμ U.G 𝔫 c₀
  have : IsClosedImmersion (orbitBaseProjMap U.G 𝔫 c₀) :=
    isClosedImmersion_orbitBaseProjMap U.G 𝔫 c₀
  have : IsAffineHom f := inferInstance
  obtain ⟨V, hV_aff, hsub, -⟩ := f.exists_isAffineOpen_superset_of_isAffineHom_proj
    (s := {y₁, y₂}) (W := ⊤) (Set.toFinite _) (fun _ _ ↦ trivial)
  exact ⟨V, hV_aff, hsub (Set.mem_insert y₁ {y₂}), hsub (Set.mem_insert_of_mem y₁ rfl)⟩

/-- Any open subset of `Spec O` (`O` local) containing `closedPoint O` equals `⊤`. -/
lemma spec_preimage_eq_top_of_closedPoint_mem {O : Type} [CommRing O] [IsLocalRing O]
    {Y : Scheme.{0}} (sec : Spec (.of O) ⟶ Y) {V : Y.Opens}
    (h : sec (closedPoint O) ∈ V) : ⊤ ≤ sec ⁻¹ᵁ V := by
  intro x _
  obtain ⟨_, ⟨f, rfl⟩, hmem, hfb⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens (R := O)).exists_subset_of_mem_open h
      (sec ⁻¹ᵁ V).isOpen
  have hunit : IsUnit f := by
    have hnot : f ∉ maximalIdeal O := hmem
    rwa [mem_maximalIdeal, mem_nonunits_iff, not_not] at hnot
  have hxf : x ∈ PrimeSpectrum.basicOpen f := by
    change f ∉ x.asIdeal
    exact fun hf ↦ x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hf hunit)
  exact hfb hxf

/-- A morphism `sec : Spec O ⟶ Y` sending `closedPoint O` into an affine open `V` factors through
`hV.fromSpec` via `sec.appLE V ⊤ _ ≫ (Scheme.ΓSpecIso (.of O)).hom`. -/
lemma spec_hom_eq_SpecMap_appLE_fromSpec {O : Type} [CommRing O] [IsLocalRing O]
    {Y : Scheme.{0}} (sec : Spec (.of O) ⟶ Y) {V : Y.Opens} (hV : IsAffineOpen V)
    (h : sec (closedPoint O) ∈ V) :
    sec = Spec.map (sec.appLE V ⊤ (spec_preimage_eq_top_of_closedPoint_mem sec h) ≫
      (Scheme.ΓSpecIso (.of O)).hom) ≫ hV.fromSpec := by
  have htop : IsAffineOpen (⊤ : (Spec (.of O)).Opens) := isAffineOpen_top _
  have h1 := hV.SpecMap_appLE_fromSpec sec htop (spec_preimage_eq_top_of_closedPoint_mem sec h)
  rw [Spec.map_comp, Category.assoc, h1, ← Category.assoc, IsAffineOpen.fromSpec_top,
    Scheme.isoSpec_Spec_inv, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.id_comp]

/-- On `D.W`, pulling back along `D.section_` agrees with `D.evalHom`. -/
private lemma section_appLE_W_eq_evalHom {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O)}
    (D : FormalCuspChartData (F := F) O toBase) (b : Γ(Y, D.W)) :
    (D.section_.appLE D.W ⊤ (spec_preimage_eq_top_of_closedPoint_mem D.section_
      (D.section_closedPoint.symm ▸ D.hc_mem)) ≫ (Scheme.ΓSpecIso (.of O)).hom).hom b =
      D.evalHom b := by
  have hspec : Spec.map (D.section_.appLE D.W ⊤
        (spec_preimage_eq_top_of_closedPoint_mem D.section_ (D.section_closedPoint.symm ▸ D.hc_mem)) ≫
        (Scheme.ΓSpecIso (.of O)).hom) ≫ D.hW.fromSpec =
      Spec.map (CommRingCat.ofHom D.evalHom) ≫ D.hW.fromSpec := by
    rw [← spec_hom_eq_SpecMap_appLE_fromSpec D.section_ D.hW (D.section_closedPoint.symm ▸ D.hc_mem)]
    rfl
  exact congrArg (fun f : Γ(Y, D.W) ⟶ CommRingCat.of O ↦ f.hom b)
    (Spec.map_injective ((cancel_mono D.hW.fromSpec).mp hspec))

/-- On any open `U ∋ D.c`, pulling back `a ∈ Γ(Y, U)` along `D.section_` equals
`D.evalStalkHom (Y.presheaf.germ U D.c hU a)`. -/
lemma section_appLE_eq_evalStalkHom {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O)}
    (D : FormalCuspChartData (F := F) O toBase)
    {U : Y.Opens} (hU : D.c ∈ U) (a : Γ(Y, U)) :
    (D.section_.appLE U ⊤ (spec_preimage_eq_top_of_closedPoint_mem D.section_
      (D.section_closedPoint.symm ▸ hU)) ≫ (Scheme.ΓSpecIso (.of O)).hom).hom a =
      D.evalStalkHom (Y.presheaf.germ U D.c hU a) := by
  obtain ⟨f, hf_le, hcf0⟩ := D.hW.exists_basicOpen_le (V := U ⊓ D.W) ⟨D.c, hU, D.hc_mem⟩ D.hc_mem
  have hcf : D.c ∈ Y.basicOpen f := hcf0
  have hf_U : Y.basicOpen f ≤ U := hf_le.trans inf_le_left
  have hf_W : Y.basicOpen f ≤ D.W := Y.basicOpen_le f
  let _ : Algebra Γ(Y, D.W) Γ(Y, Y.basicOpen f) :=
    (Y.presheaf.map (homOfLE hf_W).op).hom.toAlgebra
  have _ : IsLocalization.Away f Γ(Y, Y.basicOpen f) := D.hW.isLocalization_basicOpen f
  obtain ⟨⟨b, ⟨_, n, rfl⟩⟩, hbn⟩ :=
    IsLocalization.surj (Submonoid.powers f) (Y.presheaf.map (homOfLE hf_U).op a)
  change Y.presheaf.map (homOfLE hf_U).op a * Y.presheaf.map (homOfLE hf_W).op (f ^ n) =
    Y.presheaf.map (homOfLE hf_W).op b at hbn
  have hfn_ne : D.evalHom f ≠ 0 := by
    have hunit_germ : IsUnit (Y.presheaf.germ D.W D.c D.hc_mem f) :=
      (Scheme.mem_basicOpen Y f D.c D.hc_mem).mp hcf
    have hunit_ev : IsUnit (D.evalHom f) := by
      rw [← D.evalStalkHom_germ f]; exact hunit_germ.map D.evalStalkHom
    exact hunit_ev.ne_zero
  have hle_U := spec_preimage_eq_top_of_closedPoint_mem D.section_ (D.section_closedPoint.symm ▸ hU)
  have hle_W := spec_preimage_eq_top_of_closedPoint_mem D.section_ (D.section_closedPoint.symm ▸ D.hc_mem)
  have hle_f := spec_preimage_eq_top_of_closedPoint_mem D.section_ (D.section_closedPoint.symm ▸ hcf)
  let ev (V : Y.Opens) (hle : ⊤ ≤ D.section_ ⁻¹ᵁ V) : Γ(Y, V) →+* O :=
    (D.section_.appLE V ⊤ hle ≫ (Scheme.ΓSpecIso (.of O)).hom).hom
  have hev_res {V₁ V₂ : Y.Opens} (h12 : V₁ ≤ V₂) (h1 : ⊤ ≤ D.section_ ⁻¹ᵁ V₁)
      (h2 : ⊤ ≤ D.section_ ⁻¹ᵁ V₂) (x : Γ(Y, V₂)) :
      ev V₁ h1 (Y.presheaf.map (homOfLE h12).op x) = ev V₂ h2 x := by
    dsimp only [ev]
    change (Y.presheaf.map (homOfLE h12).op ≫ D.section_.appLE V₁ ⊤ h1 ≫
      (Scheme.ΓSpecIso (.of O)).hom).hom x = _
    rw [← Category.assoc, Scheme.Hom.map_appLE]
  have h_ev_mul : ev U hle_U a * (D.evalHom f) ^ n = D.evalHom b := by
    have h1 := congrArg (ev (Y.basicOpen f) hle_f) hbn
    rw [map_mul, hev_res hf_U hle_f hle_U, hev_res hf_W hle_f hle_W, hev_res hf_W hle_f hle_W] at h1
    rw [map_pow] at h1
    change ev U hle_U a * (D.section_.appLE D.W ⊤ _ ≫ (Scheme.ΓSpecIso (.of O)).hom).hom f ^ n =
      (D.section_.appLE D.W ⊤ _ ≫ (Scheme.ΓSpecIso (.of O)).hom).hom b at h1
    rwa [section_appLE_W_eq_evalHom D f, section_appLE_W_eq_evalHom D b] at h1
  have h_st_mul : D.evalStalkHom (Y.presheaf.germ U D.c hU a) * (D.evalHom f) ^ n = D.evalHom b := by
    have h1 := congrArg (fun x ↦ D.evalStalkHom (Y.presheaf.germ (Y.basicOpen f) D.c hcf x)) hbn
    rw [map_mul, map_mul] at h1
    have hgU : Y.presheaf.germ (Y.basicOpen f) D.c hcf (Y.presheaf.map (homOfLE hf_U).op a) =
        Y.presheaf.germ U D.c hU a :=
      TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE hf_U) D.c hcf a
    have hgW (x : Γ(Y, D.W)) : Y.presheaf.germ (Y.basicOpen f) D.c hcf
        (Y.presheaf.map (homOfLE hf_W).op x) = Y.presheaf.germ D.W D.c D.hc_mem x :=
      TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE hf_W) D.c hcf x
    rw [hgU, hgW, hgW, D.evalStalkHom_germ, D.evalStalkHom_germ, map_pow] at h1
    exact h1
  exact mul_right_cancel₀ (pow_ne_zero n hfn_ne) (h_ev_mul.trans h_st_mul.symm)

/-- If `D.evalStalkHom` agrees on `σ.app V a` and `a` for every `a ∈ Γ(Y, V)` on an affine open
`V ∋ σ D.c, D.c`, then `D.section_ ≫ σ = D.section_`. -/
theorem section_comp_eq_of_stalk_eval_eq {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O)}
    (D : FormalCuspChartData (F := F) O toBase) (σ : Y ⟶ Y)
    {V : Y.Opens} (hV : IsAffineOpen V)
    (h₁ : σ D.c ∈ V) (h₂ : D.c ∈ V)
    (heq : ∀ a : Γ(Y, V),
      D.evalStalkHom (Y.presheaf.germ (σ ⁻¹ᵁ V) D.c h₁ (σ.app V a)) =
        D.evalStalkHom (Y.presheaf.germ V D.c h₂ a)) :
    D.section_ ≫ σ = D.section_ := by
  let pt : Spec (.of O) := closedPoint O
  have h1' : (D.section_ ≫ σ) pt ∈ V := by
    change σ (D.section_ pt) ∈ V; rw [D.section_closedPoint]; exact h₁
  have h2' : D.section_ pt ∈ V := D.section_closedPoint.symm ▸ h₂
  have hs1 := spec_hom_eq_SpecMap_appLE_fromSpec (D.section_ ≫ σ) hV h1'
  have hs2 := spec_hom_eq_SpecMap_appLE_fromSpec D.section_ hV h2'
  refine hs1.trans ((congrArg (fun f ↦ Spec.map f ≫ hV.fromSpec) ?_).trans hs2.symm)
  apply CommRingCat.hom_ext; ext a
  have hcomp : ((D.section_ ≫ σ).appLE V ⊤ (spec_preimage_eq_top_of_closedPoint_mem _ h1')).hom a =
      (D.section_.appLE (σ ⁻¹ᵁ V) ⊤
        (spec_preimage_eq_top_of_closedPoint_mem D.section_
          (D.section_closedPoint.symm ▸ h₁))).hom (σ.app V a) := by
    have hle1 : σ ⁻¹ᵁ V ≤ σ ⁻¹ᵁ V := le_rfl
    have hle2 : ⊤ ≤ D.section_ ⁻¹ᵁ (σ ⁻¹ᵁ V) :=
      spec_preimage_eq_top_of_closedPoint_mem D.section_ (D.section_closedPoint.symm ▸ h₁)
    have h_app := Scheme.Hom.appLE_comp_appLE D.section_ σ V (σ ⁻¹ᵁ V) ⊤ hle1 hle2
    have h_eq := congrArg (fun f : Γ(Y, V) ⟶ Γ(Spec (.of O), ⊤) ↦ f.hom a) h_app
    change (D.section_.appLE (σ ⁻¹ᵁ V) ⊤ hle2).hom ((σ.appLE V (σ ⁻¹ᵁ V) hle1).hom a) = _ at h_eq
    rw [← Scheme.Hom.app_eq_appLE] at h_eq
    exact h_eq.symm
  change (Scheme.ΓSpecIso (.of O)).hom.hom
      (((D.section_ ≫ σ).appLE V ⊤ _).hom a) =
    (Scheme.ΓSpecIso (.of O)).hom.hom
      ((D.section_.appLE V ⊤ _).hom a)
  rw [hcomp]
  exact (section_appLE_eq_evalStalkHom D h₁ (σ.app V a)).trans
    ((heq a).trans (section_appLE_eq_evalStalkHom D h₂ a).symm)

end CommonAffine

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
