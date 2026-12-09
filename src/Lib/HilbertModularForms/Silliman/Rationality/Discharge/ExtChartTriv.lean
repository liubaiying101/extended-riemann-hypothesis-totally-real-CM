module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtDivisorSetup
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.TensorPowEval
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Normalization.Basic

/-!
# Chart Trivializations, Surjectivity of `ν0ℂ`, and Overlap Ratios (`ExtChartTriv`)

1. `trivializationOfNonvanishing` and `trivializationGenerator_ofNonvanishing`: explicit rank-one
   trivialization on any open `U ≤ M.nonvanishingLocus s` with generator `s`.
2. `surjective_ν0ℂ` and `V_chart_cover_halfSpace`: surjectivity of normalization base change `ν0ℂ`
   and full covering `⋃ j : ExtNonemptyIdx ep, V_chart ep j.1 = halfSpaceSet F`.
3. `g1_ℂ`, `s_gen_ℂ`, `t_ℂ`, `extractRatio_ℂ`, and `extractRatio_ℂ_compat` on `L0ℂ (C_ext_O ep)^{⊗ D}`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsLocalRing Limits MonoidalCategory
  NumberField NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New New.PointFn
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section LocalTrivialization

/-- Rank-one trivialization of an invertible sheaf `M` over `U ≤ M.nonvanishingLocus s`
whose `trivializationGenerator` is `s`. -/
def trivializationOfNonvanishing {Z : Scheme.{0}} (M : InvertibleSheaf Z) (U : Z.Opens)
    (s : Γ(M.obj, U)) (hU : U ≤ M.obj.nonvanishingLocus s) :
    _root_.SheafOfModules.free (R := Z.ringCatSheaf.over U) PUnit ≅ M.obj.over U :=
  let f (V : (Over U)ᵒᵖ) :
      Γ(Z, V.unop.left) →+ Γ(M.obj, V.unop.left) :=
    { toFun := fun r ↦ r • M.obj.presheaf.map V.unop.hom.op s
      map_zero' := zero_smul _ _
      map_add' := fun a b ↦ add_smul a b _ }
  let φ : _root_.SheafOfModules.unit (Z.ringCatSheaf.over U) ⟶ M.obj.over U :=
    ⟨PresheafOfModules.homMk
      { app := fun V ↦ AddCommGrpCat.ofHom (f V)
        naturality := fun {V₁ V₂} i ↦ by
          cases V₁ with | op V₁ => cases V₂ with | op V₂ =>
          ext r
          have h1 := M.obj.map_smul i.unop.left (show Γ(Z, V₁.left) from r)
            (M.obj.presheaf.map V₁.hom.op s)
          have h2 : M.obj.presheaf.map i.unop.left.op (M.obj.presheaf.map V₁.hom.op s) =
              M.obj.presheaf.map V₂.hom.op s := by
            rw [← ConcreteCategory.comp_apply, ← M.obj.presheaf.map_comp, ← op_comp,
              Subsingleton.elim (i.unop.left ≫ V₁.hom) V₂.hom]
          rw [h2] at h1; exact h1.symm }
      (fun V r x ↦ by
        cases V with | op V =>
        change ((show Γ(Z, V.left) from r) * (show Γ(Z, V.left) from x)) •
            M.obj.presheaf.map V.hom.op s =
          (show Γ(Z, V.left) from r) •
            ((show Γ(Z, V.left) from x) • M.obj.presheaf.map V.hom.op s)
        exact mul_smul _ _ _)⟩
  have : IsIso φ := by
    rw [← isIso_iff_of_reflects_iso _ (_root_.SheafOfModules.forget _)]
    have happ (V : (Over U)ᵒᵖ) : IsIso (φ.val.app V) := by
      cases V with | op V =>
      rw [ConcreteCategory.isIso_iff_bijective]
      exact (Scheme.Modules.le_nonvanishingLocus_iff s (𝟙 U)).mp hU V.left V.hom
    exact (_root_.PresheafOfModules.isoMk (fun V ↦ asIso (φ.val.app V))
      fun _ _ f ↦ φ.val.naturality f).isIso_hom
  TauCeti.SheafOfModules.freePUnitIsoUnit (Z.ringCatSheaf.over U) ≪≫ asIso φ

lemma exists_unit_smul_trivializationGenerator_ofNonvanishing {Z : Scheme.{0}}
    (M : InvertibleSheaf Z) (U : Z.Opens) (s : Γ(M.obj, U)) (hU : U ≤ M.obj.nonvanishingLocus s) :
    ∃ u : Γ(Z, U)ˣ,
      s = (u : Γ(Z, U)) • Scheme.Modules.trivializationGenerator M.obj
        (trivializationOfNonvanishing M U s hU) := by
  let t := trivializationOfNonvanishing M U s hU
  let g := Scheme.Modules.trivializationGenerator M.obj t
  have hg : g = Scheme.Modules.trivializationGenerator M.obj t := rfl
  let c : Γ(Z, U) := Scheme.Modules.trivializationCoordinate M.obj t (𝟙 U) s
  have hc : s = c • g := by
    have h := Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator
      M.obj t (𝟙 U) s
    rwa [op_id, M.obj.presheaf.map_id, ConcreteCategory.id_apply] at h
  have hbij := (Scheme.Modules.le_nonvanishingLocus_iff s (𝟙 U)).mp hU U (𝟙 U)
  obtain ⟨d, hd⟩ := hbij.2 g
  have hd' : d • s = g := by
    simpa only [Category.comp_id, op_id, M.obj.presheaf.map_id, ConcreteCategory.id_apply] using hd
  have hcd : c * d = 1 := by
    apply (Scheme.Modules.injective_smul_of_le_nonvanishingLocus hU)
    change (c * d) • s = (1 : Γ(Z, U)) • s
    rw [mul_smul, hd', ← hc, one_smul]
  refine ⟨⟨c, d, hcd, mul_comm c d ▸ hcd⟩, hc⟩

end LocalTrivialization

section CoveringAndSurjectivity

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

attribute [local instance] extOAlgebraℂ

theorem isPullback_ν0ℂ (ep : ExtParams P 𝔫 cl) :
    IsPullback (ν0ℂ ep) (pY0ℂ ep) (pC_extℂ ep) (ν0Ext (C_ext_O ep)) := by
  have hout : IsPullback (ν0ℂ ep ≫ sC_extℂ ep) (pY0ℂ ep) (Spec.map (CommRingCat.ofHom (ιO_ext ep)))
      (ν0Ext (C_ext_O ep) ≫ (C_ext_O ep).scheme.hom) := by
    rw [ν0ℂ_snd ep]
    exact (IsPullback.of_hasPullback (sY0Ext (C_ext_O ep))
      (Spec.map (CommRingCat.ofHom (ιO_ext ep)))).flip
  have hright : IsPullback (sC_extℂ ep) (pC_extℂ ep) (Spec.map (CommRingCat.ofHom (ιO_ext ep)))
      (C_ext_O ep).scheme.hom :=
    (IsPullback.of_hasPullback (C_ext_O ep).scheme.hom
      (Spec.map (CommRingCat.ofHom (ιO_ext ep)))).flip
  exact IsPullback.of_right hout (ν0ℂ_fst ep) hright

theorem surjective_ν0Ext (ep : ExtParams P 𝔫 cl) : Surjective (ν0Ext (C_ext_O ep)) := by
  have : TauCeti.Ring.IsUniversallyJapanese (O_ext ep) := isUniversallyJapanese_O_ext ep
  have : IsProper (C_ext_O ep).scheme.hom := isProper_rmExtNullClosure (C_ext_O ep)
  have : IsLocallyNoetherian (C_ext_O ep).scheme.left :=
    LocallyOfFiniteType.isLocallyNoetherian (C_ext_O ep).scheme.hom
  have : IsFinite (ν0Ext (C_ext_O ep)) := isFinite_ν0Ext (C_ext_O ep)
  have hdom : IsDominant (ν0Ext (C_ext_O ep)) := by
    dsimp only [ν0Ext]; exact Scheme.Hom.isDominant_fromNormalization _
  have hcl : IsClosedMap (ν0Ext (C_ext_O ep)) := (ν0Ext (C_ext_O ep)).isClosedMap
  constructor; intro y
  have hmem : y ∈ closure (Set.range (ν0Ext (C_ext_O ep))) := by
    rw [hdom.denseRange.closure_eq]; trivial
  rwa [hcl.isClosed_range.closure_eq] at hmem

theorem surjective_ν0ℂ (ep : ExtParams P 𝔫 cl) : Surjective (ν0ℂ ep) :=
  MorphismProperty.of_isPullback (isPullback_ν0ℂ ep).flip (surjective_ν0Ext ep)

theorem nonempty_W_ℂ_of_nonempty_V_chart (ep : ExtParams P 𝔫 cl) (j : ExtIndex ep)
    (hV : (V_chart ep j).Nonempty) : Nonempty (W_ℂ ep j) := by
  obtain ⟨z, hz⟩ := hV
  have hl := ptC_of_V_chart_landsIn ep j hz
  let y : C_ext_ℂ ep := ptC_of_V_chart ep z (closedPoint ℂ)
  have hy : y ∈ V_ℂ ep j := landsIn_iff_mem.mp hl
  obtain ⟨x, hx⟩ := (surjective_ν0ℂ ep).surj y
  refine ⟨⟨x, ?_⟩⟩
  rw [W_ℂ_eq_preimage_V_ℂ]; show ν0ℂ ep x ∈ V_ℂ ep j; rw [hx]; exact hy

theorem V_chart_cover_halfSpace (ep : ExtParams P 𝔫 cl) {z : InfinitePlace F → ℂ}
    (hz : z ∈ halfSpaceSet F) : ∃ j : ExtNonemptyIdx ep, z ∈ V_chart ep j.1 := by
  let τ : HilbertHalfSpace F := fun p ↦ UpperHalfPlane.ofComplex (z p)
  have hcoords : (rmExtBundle (C_ext_O ep)).IsHomogeneousCoords ((C_ext_O ep).point τ).left
      (rmExtNullCoords ep τ) := by
    dsimp only [rmExtBundle]
    rw [New.LineBundle.IsHomogeneousCoords.pull_iff, ← Over.comp_left, (C_ext_O ep).point_comp_proj]
    exact rmExtNullCoordPoint_isHomogeneousCoords ep (ιO_ext ep) τ
  obtain ⟨j, hj⟩ := hcoords.exists_ne_zero
  have hzj : z ∈ V_chart ep j := ⟨hz, hj⟩
  exact ⟨⟨j, nonempty_W_ℂ_of_nonempty_V_chart ep j ⟨z, hzj⟩⟩, hzj⟩

end CoveringAndSurjectivity

section ComplexBundleCharts

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

attribute [local instance] extOAlgebraℂ

/-- Global section `g1_ℂ ep i` of `L0ℂ (C_ext_O ep)` obtained by pulling back `g1_ext_i ep i`. -/
def g1_ℂ (ep : ExtParams P 𝔫 cl) (i : ExtIndex ep) : Γ((L0ℂ (C_ext_O ep)).obj, ⊤) :=
  (pY0ℂ ep).pullbackSectionsLE (L0Ext_O ep).obj ⊤ ⊤ (Scheme.Hom.preimage_top _).ge (g1_ext_i ep i)

lemma nonvanishingLocus_g1_ℂ (ep : ExtParams P 𝔫 cl) (i : ExtIndex ep) :
    (L0ℂ (C_ext_O ep)).obj.nonvanishingLocus (g1_ℂ ep i) = W_ℂ ep i := by
  have h1 := Scheme.Hom.nonvanishingLocus_pullbackSectionsLE (pY0ℂ ep) (M := (L0Ext_O ep).obj)
    (Scheme.Hom.preimage_top _).ge (g1_ext_i ep i)
  rw [nonvanishingLocus_g1_ext_i, top_inf_eq] at h1
  convert h1
  · exact InvertibleSheaf.pullback_obj_obj (pY0ℂ ep) (L0Ext_O ep)
  · exact HEq.rfl

/-- Restricted generator `g1_W_ℂ ep i` of `L0ℂ` on `W_ℂ ep i`. -/
def g1_W_ℂ (ep : ExtParams P 𝔫 cl) (i : ExtIndex ep) : Γ((L0ℂ (C_ext_O ep)).obj, W_ℂ ep i) :=
  (L0ℂ (C_ext_O ep)).obj.presheaf.map (homOfLE le_top : W_ℂ ep i ⟶ ⊤).op (g1_ℂ ep i)

/-- Tensor-power generator `s_gen_ℂ ep D i` of `L0ℂ^{⊗ D}` on `W_ℂ ep i`. -/
def s_gen_ℂ (ep : ExtParams P 𝔫 cl) (D : ℕ) (i : ExtIndex ep) :
    Γ((TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj, W_ℂ ep i) :=
  sectionTensorPow (L0ℂ (C_ext_O ep)) D (g1_W_ℂ ep i)

lemma nonvanishingLocus_s_gen_ℂ (ep : ExtParams P 𝔫 cl) {D : ℕ} (hD : 0 < D) (i : ExtIndex ep) :
    W_ℂ ep i ≤ (TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj.nonvanishingLocus (s_gen_ℂ ep D i) := by
  rw [s_gen_ℂ, sectionTensorPow_eq_tensorPowSection, ← Iso.symm_hom,
    Scheme.Modules.nonvanishingLocus_hom_app, Scheme.Modules.nonvanishingLocus_tensorPowSection _ hD,
    g1_W_ℂ, Scheme.Modules.nonvanishingLocus_map, nonvanishingLocus_g1_ℂ]
  exact le_inf le_rfl le_rfl

/-- Local rank-one trivialization `t_ℂ` of `(TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D)` on `W_ℂ ep j.1`. -/
def t_ℂ (ep : ExtParams P 𝔫 cl) {D : ℕ} (hD : 0 < D) (j : ExtNonemptyIdx ep) :
    _root_.SheafOfModules.free (R := (Y0ℂ (C_ext_O ep)).ringCatSheaf.over (W_ℂ ep j.1)) PUnit ≅
      (TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj.over (W_ℂ ep j.1) :=
  trivializationOfNonvanishing (TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D) (W_ℂ ep j.1)
    (s_gen_ℂ ep D j.1) (nonvanishingLocus_s_gen_ℂ ep hD j.1)

lemma exists_unit_smul_trivializationGenerator_t_ℂ (ep : ExtParams P 𝔫 cl) {D : ℕ}
    (hD : 0 < D) (j : ExtNonemptyIdx ep) :
    ∃ u : Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1)ˣ,
      s_gen_ℂ ep D j.1 = (u : Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1)) •
        Scheme.Modules.trivializationGenerator
          (TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj (t_ℂ ep hD j) :=
  exists_unit_smul_trivializationGenerator_ofNonvanishing _ _ _ _

/-- Unique local coordinate ratio `extractRatio_ℂ ep D j s ∈ Γ(Y0ℂ, W_ℂ ep j.1)`
satisfying `s|_{W_ℂ ep j.1} = extractRatio_ℂ ep D j s • s_gen_ℂ ep D j.1`. -/
def extractRatio_ℂ (ep : ExtParams P 𝔫 cl) (D : ℕ) (j : ExtNonemptyIdx ep)
    (s : Γ((TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj, ⊤)) :
    Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1) :=
  (exists_smul_sectionTensorPow (L0ℂ (C_ext_O ep)) (g1_ℂ ep j.1)
    (nonvanishingLocus_g1_ℂ ep j.1).ge D
    ((TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj.presheaf.map
      (homOfLE le_top : W_ℂ ep j.1 ⟶ ⊤).op s)).choose

lemma extractRatio_ℂ_spec (ep : ExtParams P 𝔫 cl) (D : ℕ) (j : ExtNonemptyIdx ep)
    (s : Γ((TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj, ⊤)) :
    (TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj.presheaf.map (homOfLE le_top : W_ℂ ep j.1 ⟶ ⊤).op s =
      extractRatio_ℂ ep D j s • s_gen_ℂ ep D j.1 :=
  (exists_smul_sectionTensorPow (L0ℂ (C_ext_O ep)) (g1_ℂ ep j.1)
    (nonvanishingLocus_g1_ℂ ep j.1).ge D _).choose_spec

lemma extractRatio_ℂ_eq_iff (ep : ExtParams P 𝔫 cl) {D : ℕ} (hD : 0 < D) (j : ExtNonemptyIdx ep)
    (s : Γ((TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj, ⊤)) (r : Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1)) :
    extractRatio_ℂ ep D j s = r ↔
      (TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj.presheaf.map (homOfLE le_top : W_ℂ ep j.1 ⟶ ⊤).op s =
        r • s_gen_ℂ ep D j.1 := by
  constructor
  · rintro rfl; exact extractRatio_ℂ_spec ep D j s
  · intro hr
    exact (Scheme.Modules.injective_smul_of_le_nonvanishingLocus (nonvanishingLocus_s_gen_ℂ ep hD j.1))
      ((extractRatio_ℂ_spec ep D j s).symm.trans hr)

lemma extractRatio_ℂ_add (ep : ExtParams P 𝔫 cl) {D : ℕ} (hD : 0 < D) (j : ExtNonemptyIdx ep)
    (s₁ s₂ : Γ((TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj, ⊤)) :
    extractRatio_ℂ ep D j (s₁ + s₂) = extractRatio_ℂ ep D j s₁ + extractRatio_ℂ ep D j s₂ := by
  rw [extractRatio_ℂ_eq_iff ep hD, map_add, extractRatio_ℂ_spec, extractRatio_ℂ_spec, add_smul]

lemma extractRatio_ℂ_smul (ep : ExtParams P 𝔫 cl) {D : ℕ} (hD : 0 < D) (j : ExtNonemptyIdx ep)
    (c : ℂ) (s : Γ((TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj, ⊤)) :
    letI : (Y0ℂ (C_ext_O ep)).Over (Spec (.of ℂ)) := ⟨sY0ℂ ep⟩
    letI : Module ℂ Γ((TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj, ⊤) :=
      Scheme.Modules.sectionsBaseModule ℂ (TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj ⊤
    letI := y0CAlgebra ep (W_ℂ ep j.1)
    extractRatio_ℂ ep D j (c • s) = algebraMap ℂ Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1) c *
      extractRatio_ℂ ep D j s := by
  let : (Y0ℂ (C_ext_O ep)).Over (Spec (.of ℂ)) := ⟨sY0ℂ ep⟩
  let := y0CAlgebra ep (W_ℂ ep j.1)
  rw [extractRatio_ℂ_eq_iff ep hD]
  have hs_eq : (Scheme.Modules.sectionsBaseModule ℂ
        (TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj ⊤).smul c s =
      ((Y0ℂ (C_ext_O ep)).baseRingToStructurePresheaf ℂ).app (op ⊤) c • s := rfl
  change (TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj.presheaf.map (homOfLE le_top : W_ℂ ep j.1 ⟶ ⊤).op
      ((Scheme.Modules.sectionsBaseModule ℂ
        (TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj ⊤).smul c s) = _
  rw [hs_eq, (TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj.map_smul, extractRatio_ℂ_spec, smul_smul]
  congr 1
  rw [y0CAlgebra_eq_baseRing]
  change (ConcreteCategory.hom ((Y0ℂ (C_ext_O ep)).presheaf.map (homOfLE le_top : W_ℂ ep j.1 ⟶ ⊤).op))
      (((Y0ℂ (C_ext_O ep)).baseRingToStructurePresheaf ℂ).app (op ⊤) c) * _ = _
  rw [← ConcreteCategory.comp_apply,
    ← ((Y0ℂ (C_ext_O ep)).baseRingToStructurePresheaf ℂ).naturality (homOfLE le_top : W_ℂ ep j.1 ⟶ ⊤).op]
  rfl

lemma pY0ℂ_appLE_ratio_Y0 (ep : ExtParams P 𝔫 cl) (j : ExtNonemptyIdx ep) (k : ExtIndex ep) :
    ((pY0ℂ ep).appLE (W_ext ep j.1) (W_ℂ ep j.1) le_rfl).hom (ratio_Y0 ep j.1 k) =
      extRatioA ep j k := by
  apply evChart_ext_injective ep j
  ext z hz
  rw [extRatioA_eval ep j k hz]
  let pC : C_ext_ℂ ep ⟶ ProjSpace (ExtIndex ep) :=
    pC_extℂ ep ≫ ((C_ext_O ep).proj ()).left ≫ Limits.prod.fst
  let pY : Y0ℂ (C_ext_O ep) ⟶ ProjSpace (ExtIndex ep) := pY0ℂ ep ≫ πY0_ext ep
  have hcomp : ν0ℂ ep ≫ pC = pY := by
    dsimp only [pC, pY, πY0_ext]; rw [← Category.assoc, ν0ℂ_fst]; simp only [Category.assoc]
  let cs : Γ(ProjSpace (ExtIndex ep), (ProjSpace.hyperplaneBundle (ExtIndex ep)).opens j.1) :=
    ProjSpace.coordSection j.1 k
  have hpC_le : V_ℂ ep j.1 ≤ pC ⁻¹ᵁ (ProjSpace.hyperplaneBundle (ExtIndex ep)).opens j.1 := by
    dsimp only [pC, V_ℂ, V_O]; rw [Scheme.Hom.comp_preimage]; rfl
  have h_eq : ((pY0ℂ ep).appLE (W_ext ep j.1) (W_ℂ ep j.1) le_rfl).hom (ratio_Y0 ep j.1 k) =
      ((ν0ℂ ep).appLE (V_ℂ ep j.1) (W_ℂ ep j.1) (W_ℂ_eq_preimage_V_ℂ ep j.1).le).hom
        ((pC.appLE ((ProjSpace.hyperplaneBundle (ExtIndex ep)).opens j.1) (V_ℂ ep j.1) hpC_le).hom cs) := by
    dsimp only [ratio_Y0]
    change (((πY0_ext ep).appLE _ _ le_rfl ≫ (pY0ℂ ep).appLE _ _ le_rfl).hom) cs =
      (((pC.appLE _ _ hpC_le ≫ (ν0ℂ ep).appLE _ _ _)).hom) cs
    rw [Scheme.Hom.appLE_comp_appLE (pY0ℂ ep) (πY0_ext ep),
      Scheme.Hom.appLE_comp_appLE (ν0ℂ ep) pC]
    exact ConcreteCategory.congr_hom (by congr 1; exact hcomp.symm) cs
  rw [h_eq, evChart_ext_comp_ν0ℂ]
  have hpt : ptC_of_V_chart ep z ≫ pC =
      ((C_ext_O ep).point (fun p ↦ UpperHalfPlane.ofComplex (z p))).left ≫
        ((C_ext_O ep).proj ()).left ≫ Limits.prod.fst := by
    dsimp only [pC]; rw [← Category.assoc, ptC_of_V_chart_fst]
  have hl := ptC_of_V_chart_landsIn ep j.1 hz
  have hl' : LandsIn (ptC_of_V_chart ep z) (pC ⁻¹ᵁ (ProjSpace.hyperplaneBundle (ExtIndex ep)).opens j.1) :=
    hl
  change ofSection ((pC.appLE ((ProjSpace.hyperplaneBundle (ExtIndex ep)).opens j.1)
      (V_ℂ ep j.1) hpC_le).hom cs) (.of ℂ) (ptC_of_V_chart ep z) = _
  rw [PointFn.ofSection_appLE pC hpC_le cs hl', hpt]
  have htr : ofSection cs (.of ℂ) (((C_ext_O ep).point (fun p ↦ UpperHalfPlane.ofComplex (z p))).left ≫
        ((C_ext_O ep).proj ()).left ≫ Limits.prod.fst) =
      (rmExtBundle (C_ext_O ep)).transition j.1 k (.of ℂ)
        ((C_ext_O ep).point (fun p ↦ UpperHalfPlane.ofComplex (z p))).left := rfl
  have hcoords : (rmExtBundle (C_ext_O ep)).IsHomogeneousCoords
      ((C_ext_O ep).point (fun p ↦ UpperHalfPlane.ofComplex (z p))).left
      (rmExtNullCoords ep (fun p ↦ UpperHalfPlane.ofComplex (z p))) := by
    dsimp only [rmExtBundle]
    rw [New.LineBundle.IsHomogeneousCoords.pull_iff, ← Over.comp_left, (C_ext_O ep).point_comp_proj]
    exact rmExtNullCoordPoint_isHomogeneousCoords ep (ιO_ext ep) _
  rw [htr, hcoords.transition_eq_mul_inverse hz.2.isUnit k, Ring.inverse_eq_inv', div_eq_mul_inv]; rfl

lemma g1_ℂ_rel (ep : ExtParams P 𝔫 cl) (j k : ExtNonemptyIdx ep) :
    let W := W_ℂ ep j.1 ⊓ W_ℂ ep k.1
    (L0ℂ (C_ext_O ep)).obj.presheaf.map (homOfLE le_top : W ⟶ ⊤).op (g1_ℂ ep k.1) =
      ((Y0ℂ (C_ext_O ep)).presheaf.map (homOfLE inf_le_left : W ⟶ W_ℂ ep j.1).op
          (extRatioA ep j k.1)) •
        (L0ℂ (C_ext_O ep)).obj.presheaf.map (homOfLE le_top : W ⟶ ⊤).op (g1_ℂ ep j.1) := by
  intro W
  let W_O := W_ext ep j.1 ⊓ W_ext ep k.1
  have hW_O : W ≤ pY0ℂ ep ⁻¹ᵁ W_O := (Scheme.Hom.preimage_inf (pY0ℂ ep)).ge
  have h1 : (L0ℂ (C_ext_O ep)).obj.presheaf.map (homOfLE le_top : W ⟶ ⊤).op (g1_ℂ ep k.1) =
      (pY0ℂ ep).pullbackSectionsLE (L0Ext_O ep).obj W_O W hW_O
        ((L0Ext_O ep).obj.presheaf.map (homOfLE le_top : W_O ⟶ ⊤).op (g1_ext_i ep k.1)) := by
    dsimp only [g1_ℂ]
    change ((Scheme.Modules.pullback (pY0ℂ ep)).obj (L0Ext_O ep).obj).presheaf.map
        (homOfLE le_top : W ⟶ ⊤).op _ = _
    rw [Scheme.Hom.presheaf_map_pullbackSectionsLE, Scheme.Hom.pullbackSectionsLE_map]
  have h2 : (L0ℂ (C_ext_O ep)).obj.presheaf.map (homOfLE le_top : W ⟶ ⊤).op (g1_ℂ ep j.1) =
      (pY0ℂ ep).pullbackSectionsLE (L0Ext_O ep).obj W_O W hW_O
        ((L0Ext_O ep).obj.presheaf.map (homOfLE le_top : W_O ⟶ ⊤).op (g1_ext_i ep j.1)) := by
    dsimp only [g1_ℂ]
    change ((Scheme.Modules.pullback (pY0ℂ ep)).obj (L0Ext_O ep).obj).presheaf.map
        (homOfLE le_top : W ⟶ ⊤).op _ = _
    rw [Scheme.Hom.presheaf_map_pullbackSectionsLE, Scheme.Hom.pullbackSectionsLE_map]
  have h3 : ((pY0ℂ ep).appLE W_O W hW_O).hom
        ((Y0Ext_O ep).presheaf.map (homOfLE inf_le_left : W_O ⟶ W_ext ep j.1).op (ratio_Y0 ep j.1 k.1)) =
      (Y0ℂ (C_ext_O ep)).presheaf.map (homOfLE inf_le_left : W ⟶ W_ℂ ep j.1).op (extRatioA ep j k.1) := by
    rw [← pY0ℂ_appLE_ratio_Y0 ep j k.1, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
      Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
  rw [h1, h2, g1_ext_i_rel ep j.1 k.1, map_smulₛₗ, h3]; rfl

theorem extractRatio_ℂ_compat (ep : ExtParams P 𝔫 cl) {D : ℕ} (hD : 0 < D)
    (j k : ExtNonemptyIdx ep) (s : Γ((TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj, ⊤)) :
    let W := W_ℂ ep j.1 ⊓ W_ℂ ep k.1
    (Y0ℂ (C_ext_O ep)).presheaf.map (homOfLE inf_le_left : W ⟶ W_ℂ ep j.1).op (extractRatio_ℂ ep D j s) =
      ((Y0ℂ (C_ext_O ep)).presheaf.map (homOfLE inf_le_left : W ⟶ W_ℂ ep j.1).op (extRatioA ep j k.1)) ^ D *
        (Y0ℂ (C_ext_O ep)).presheaf.map (homOfLE inf_le_right : W ⟶ W_ℂ ep k.1).op (extractRatio_ℂ ep D k s) := by
  intro W
  have hnv : W ≤ (TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj.nonvanishingLocus
      (sectionTensorPow (L0ℂ (C_ext_O ep)) D
        ((L0ℂ (C_ext_O ep)).obj.presheaf.map (homOfLE le_top : W ⟶ ⊤).op (g1_ℂ ep j.1))) := by
    rw [sectionTensorPow_eq_tensorPowSection, ← Iso.symm_hom,
      Scheme.Modules.nonvanishingLocus_hom_app, Scheme.Modules.nonvanishingLocus_tensorPowSection _ hD,
      Scheme.Modules.nonvanishingLocus_map, nonvanishingLocus_g1_ℂ]
    exact le_inf le_rfl inf_le_left
  refine Scheme.Modules.injective_smul_of_le_nonvanishingLocus hnv ?_
  dsimp only
  have hs_j := congrArg ((TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj.presheaf.map
    (homOfLE inf_le_left : W ⟶ W_ℂ ep j.1).op) (extractRatio_ℂ_spec ep D j s)
  have hs_k := congrArg ((TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj.presheaf.map
    (homOfLE inf_le_right : W ⟶ W_ℂ ep k.1).op) (extractRatio_ℂ_spec ep D k s)
  have hm_j := (TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj.map_smul
    (homOfLE inf_le_left : W ⟶ W_ℂ ep j.1) (extractRatio_ℂ ep D j s) (s_gen_ℂ ep D j.1)
  have hm_k := (TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj.map_smul
    (homOfLE inf_le_right : W ⟶ W_ℂ ep k.1) (extractRatio_ℂ ep D k s) (s_gen_ℂ ep D k.1)
  have hg1_j : (L0ℂ (C_ext_O ep)).obj.presheaf.map (homOfLE inf_le_left : W ⟶ W_ℂ ep j.1).op (g1_W_ℂ ep j.1) =
      (L0ℂ (C_ext_O ep)).obj.presheaf.map (homOfLE le_top : W ⟶ ⊤).op (g1_ℂ ep j.1) := by
    dsimp only [g1_W_ℂ]; rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]; rfl
  have hg1_k : (L0ℂ (C_ext_O ep)).obj.presheaf.map (homOfLE inf_le_right : W ⟶ W_ℂ ep k.1).op (g1_W_ℂ ep k.1) =
      (L0ℂ (C_ext_O ep)).obj.presheaf.map (homOfLE le_top : W ⟶ ⊤).op (g1_ℂ ep k.1) := by
    dsimp only [g1_W_ℂ]; rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]; rfl
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp] at hs_j hs_k
  rw [hm_j, s_gen_ℂ, map_sectionTensorPow, hg1_j] at hs_j
  rw [hm_k, s_gen_ℂ, map_sectionTensorPow, hg1_k] at hs_k
  have heq : (Y0ℂ (C_ext_O ep)).presheaf.map (homOfLE inf_le_left : W ⟶ W_ℂ ep j.1).op (extractRatio_ℂ ep D j s) •
        sectionTensorPow (L0ℂ (C_ext_O ep)) D ((L0ℂ (C_ext_O ep)).obj.presheaf.map (homOfLE le_top : W ⟶ ⊤).op (g1_ℂ ep j.1)) =
      (Y0ℂ (C_ext_O ep)).presheaf.map (homOfLE inf_le_right : W ⟶ W_ℂ ep k.1).op (extractRatio_ℂ ep D k s) •
        sectionTensorPow (L0ℂ (C_ext_O ep)) D ((L0ℂ (C_ext_O ep)).obj.presheaf.map (homOfLE le_top : W ⟶ ⊤).op (g1_ℂ ep k.1)) := by
    rw [← hs_j, ← hs_k]; rfl
  rw [heq, g1_ℂ_rel ep j k, sectionTensorPow_smul, smul_smul, mul_comm]

end ComplexBundleCharts

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
