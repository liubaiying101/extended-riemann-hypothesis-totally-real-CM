module

public import Lib.HilbertModularForms.Silliman.ConstTerm.PullbackAffineSections
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtChartRatio
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtCuspEscape
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtGalL
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtY0Integrality
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.OpenHolomorphic
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic

/-!
# Complex Charts Setup on `Y0ℂ` and `C_ext_ℂ` (`ExtChartSetup`)

Defines `C_ext_ℂ`, `ν0ℂ : Y0ℂ ⟶ C_ext_ℂ`, affine charts `V_O`, `V_ℂ`, `W_ℂ`, `ExtNonemptyIdx`,
`V_chart`, `ptC_of_V_chart`, and proves `IsNoetherianRing`, `Algebra.FiniteType ℂ`, and
`IsIntegrallyClosed` on `Γ(Y0ℂ, W_ℂ ep j)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsLocalRing Limits NumberField
  NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry TopologicalSpace
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame New New.PointFn
open scoped Classical nonZeroDivisors NumberField TensorProduct Topology

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section ChartSetup

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

/-- Canonical `(O_ext ep)`-algebra structure on `ℂ` via `ιO_ext ep`. -/
@[instance_reducible]
def extOAlgebraℂ (ep : ExtParams P 𝔫 cl) : Algebra (O_ext ep) ℂ :=
  (ιO_ext ep).toAlgebra

attribute [local instance] extOAlgebraℂ

/-- Complex base change `C_ext_ℂ ep := (C_ext_O ep).scheme.left ×_{Spec (O_ext ep)} Spec ℂ`. -/
abbrev C_ext_ℂ (ep : ExtParams P 𝔫 cl) : Scheme.{0} :=
  pullback (C_ext_O ep).scheme.hom (Spec.map (CommRingCat.ofHom (ιO_ext ep)))

/-- Projection `C_ext_ℂ ep ⟶ (C_ext_O ep).scheme.left`. -/
abbrev pC_extℂ (ep : ExtParams P 𝔫 cl) : C_ext_ℂ ep ⟶ (C_ext_O ep).scheme.left :=
  pullback.fst (C_ext_O ep).scheme.hom (Spec.map (CommRingCat.ofHom (ιO_ext ep)))

/-- Structure morphism `C_ext_ℂ ep ⟶ Spec ℂ`. -/
abbrev sC_extℂ (ep : ExtParams P 𝔫 cl) : C_ext_ℂ ep ⟶ Spec (.of ℂ) :=
  pullback.snd (C_ext_O ep).scheme.hom (Spec.map (CommRingCat.ofHom (ιO_ext ep)))

/-- Projection `Y0ℂ (C_ext_O ep) ⟶ Y0Ext_O ep`. -/
abbrev pY0ℂ (ep : ExtParams P 𝔫 cl) : Y0ℂ (C_ext_O ep) ⟶ Y0Ext_O ep :=
  pullback.fst (sY0Ext (C_ext_O ep)) (Spec.map (CommRingCat.ofHom (ιO_ext ep)))

/-- Structure morphism `Y0ℂ (C_ext_O ep) ⟶ Spec ℂ`. -/
abbrev sY0ℂ (ep : ExtParams P 𝔫 cl) : Y0ℂ (C_ext_O ep) ⟶ Spec (.of ℂ) :=
  pullback.snd (sY0Ext (C_ext_O ep)) (Spec.map (CommRingCat.ofHom (ιO_ext ep)))

/-- Induced finite birational morphism `ν0ℂ ep : Y0ℂ (C_ext_O ep) ⟶ C_ext_ℂ ep`. -/
def ν0ℂ (ep : ExtParams P 𝔫 cl) : Y0ℂ (C_ext_O ep) ⟶ C_ext_ℂ ep :=
  pullback.lift (pY0ℂ ep ≫ ν0Ext (C_ext_O ep)) (sY0ℂ ep)
    (by rw [Category.assoc, show ν0Ext (C_ext_O ep) ≫ (C_ext_O ep).scheme.hom =
      sY0Ext (C_ext_O ep) from rfl, pullback.condition])

@[reassoc (attr := simp)]
lemma ν0ℂ_fst (ep : ExtParams P 𝔫 cl) :
    ν0ℂ ep ≫ pC_extℂ ep = pY0ℂ ep ≫ ν0Ext (C_ext_O ep) :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma ν0ℂ_snd (ep : ExtParams P 𝔫 cl) : ν0ℂ ep ≫ sC_extℂ ep = sY0ℂ ep :=
  pullback.lift_snd _ _ _

/-- Standard hyperplane chart `V_O ep j` on `(C_ext_O ep).scheme.left`. -/
abbrev V_O (ep : ExtParams P 𝔫 cl) (j : ExtIndex ep) : (C_ext_O ep).scheme.left.Opens :=
  (rmExtBundle (C_ext_O ep)).opens j

/-- Complex chart `V_ℂ ep j` on `C_ext_ℂ ep`. -/
abbrev V_ℂ (ep : ExtParams P 𝔫 cl) (j : ExtIndex ep) : (C_ext_ℂ ep).Opens :=
  pC_extℂ ep ⁻¹ᵁ V_O ep j

/-- Complex chart `W_ℂ ep j` on `Y0ℂ (C_ext_O ep)`. -/
abbrev W_ℂ (ep : ExtParams P 𝔫 cl) (j : ExtIndex ep) : (Y0ℂ (C_ext_O ep)).Opens :=
  pY0ℂ ep ⁻¹ᵁ W_ext ep j

lemma W_ext_eq_preimage_V_O (ep : ExtParams P 𝔫 cl) (j : ExtIndex ep) :
    W_ext ep j = ν0Ext (C_ext_O ep) ⁻¹ᵁ V_O ep j := by
  ext x
  rfl

lemma W_ℂ_eq_preimage_V_ℂ (ep : ExtParams P 𝔫 cl) (j : ExtIndex ep) :
    W_ℂ ep j = ν0ℂ ep ⁻¹ᵁ V_ℂ ep j := by
  rw [W_ℂ, W_ext_eq_preimage_V_O, V_ℂ, ← Scheme.Hom.comp_preimage,
    ← Scheme.Hom.comp_preimage, ν0ℂ_fst]

lemma isAffineOpen_V_O (ep : ExtParams P 𝔫 cl) (j : ExtIndex ep) :
    IsAffineOpen (V_O ep j) := by
  have : Finite (ExtIndex ep) := ep.instFiniteExt
  exact Classical.choose ((isProjEmbedding_rmExtBundle (C_ext_O ep)).exists_affine_chart j)

lemma isAffineOpen_W_ext (ep : ExtParams P 𝔫 cl) (j : ExtIndex ep) :
    IsAffineOpen (W_ext ep j) := by
  have : TauCeti.Ring.IsUniversallyJapanese (O_ext ep) := isUniversallyJapanese_O_ext ep
  have : IsFinite (ν0Ext (C_ext_O ep)) := isFinite_ν0Ext (C_ext_O ep)
  rw [W_ext_eq_preimage_V_O]
  exact (isAffineOpen_V_O ep j).preimage (ν0Ext (C_ext_O ep))

lemma isAffineHom_pC_extℂ (ep : ExtParams P 𝔫 cl) : IsAffineHom (pC_extℂ ep) :=
  let _ : IsAffineHom (Spec.map (CommRingCat.ofHom (ιO_ext ep))) := inferInstance
  isAffineHom_isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback _ _).flip inferInstance

lemma isAffineHom_pY0ℂ (ep : ExtParams P 𝔫 cl) : IsAffineHom (pY0ℂ ep) :=
  let _ : IsAffineHom (Spec.map (CommRingCat.ofHom (ιO_ext ep))) := inferInstance
  isAffineHom_isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback _ _).flip inferInstance

lemma isAffineOpen_V_ℂ (ep : ExtParams P 𝔫 cl) (j : ExtIndex ep) :
    IsAffineOpen (V_ℂ ep j) :=
  have := isAffineHom_pC_extℂ ep
  (isAffineOpen_V_O ep j).preimage (pC_extℂ ep)

lemma isAffineOpen_W_ℂ (ep : ExtParams P 𝔫 cl) (j : ExtIndex ep) :
    IsAffineOpen (W_ℂ ep j) :=
  have := isAffineHom_pY0ℂ ep
  (isAffineOpen_W_ext ep j).preimage (pY0ℂ ep)

/-- Canonical `ℂ`-algebra structure on `Γ(Y0ℂ (C_ext_O ep), W)` via `sY0ℂ ep`. -/
@[instance_reducible]
def y0CAlgebra (ep : ExtParams P 𝔫 cl) (W : (Y0ℂ (C_ext_O ep)).Opens) :
    Algebra ℂ Γ(Y0ℂ (C_ext_O ep), W) :=
  (toOpenR' (sY0Ext (C_ext_O ep)) ℂ W).toAlgebra

/-- Canonical `ℂ`-algebra structure on `Γ(C_ext_ℂ ep, V)` via `sC_extℂ ep`. -/
@[instance_reducible]
def cExtCAlgebra (ep : ExtParams P 𝔫 cl) (V : (C_ext_ℂ ep).Opens) :
    Algebra ℂ Γ(C_ext_ℂ ep, V) :=
  (toOpenR' (C_ext_O ep).scheme.hom ℂ V).toAlgebra

lemma y0CAlgebra_eq_baseRing (ep : ExtParams P 𝔫 cl) (W : (Y0ℂ (C_ext_O ep)).Opens) (c : ℂ) :
    letI : (Y0ℂ (C_ext_O ep)).Over (Spec (.of ℂ)) := ⟨sY0ℂ ep⟩
    letI := y0CAlgebra ep W
    algebraMap ℂ Γ(Y0ℂ (C_ext_O ep), W) c =
      (((Y0ℂ (C_ext_O ep)).baseRingToStructurePresheaf ℂ).app (op W)).hom c := by
  let _ : (Y0ℂ (C_ext_O ep)).Over (Spec (.of ℂ)) := ⟨sY0ℂ ep⟩
  rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE]
  rfl

lemma finiteType_W_ℂ (ep : ExtParams P 𝔫 cl) (j : ExtIndex ep) :
    letI := y0CAlgebra ep (W_ℂ ep j)
    Algebra.FiniteType ℂ Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j) := by
  have : TauCeti.Ring.IsUniversallyJapanese (O_ext ep) := isUniversallyJapanese_O_ext ep
  have _ : IsProper (sY0Ext (C_ext_O ep)) := isProper_sY0Ext (C_ext_O ep)
  have _ : IsProper (sY0ℂ ep) := inferInstance
  let hft := (sY0ℂ ep).finiteType_ΓSpecIso_inv_comp_appLE (isAffineOpen_W_ℂ ep j)
  let A1 : Algebra ℂ Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j) :=
    ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (sY0ℂ ep).appLE ⊤ (W_ℂ ep j) le_top).hom.toAlgebra
  have hAlg : y0CAlgebra ep (W_ℂ ep j) = A1 :=
    Algebra.algebra_ext _ _ fun _ ↦ rfl
  rw [hAlg]
  exact hft

lemma isNoetherianRing_W_ℂ (ep : ExtParams P 𝔫 cl) (j : ExtIndex ep) :
    IsNoetherianRing Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j) := by
  let _ := y0CAlgebra ep (W_ℂ ep j)
  have _ := finiteType_W_ℂ ep j
  exact Algebra.FiniteType.isNoetherianRing ℂ _

lemma isIntegrallyClosed_W_ℂ (ep : ExtParams P 𝔫 cl) (j : ExtIndex ep)
    [Nonempty (W_ℂ ep j)] :
    IsIntegrallyClosed Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j) := by
  have : TauCeti.Ring.IsUniversallyJapanese (O_ext ep) := isUniversallyJapanese_O_ext ep
  have _ := (isNormalScheme_and_locallyNoetherian_Y0ℂ (hιO_ext ep) (C_ext_O ep)).1
  have _ : AlgebraicGeometry.IsIntegral (Y0ℂ (C_ext_O ep)) := isIntegral_Y0ℂ_ext ep
  exact IsNormalScheme.isIntegrallyClosed_of_isAffineOpen (isAffineOpen_W_ℂ ep j)

/-- Index subtype of nonempty charts `W_ℂ ep j`. -/
abbrev ExtNonemptyIdx (ep : ExtParams P 𝔫 cl) : Type :=
  {j : ExtIndex ep // Nonempty (W_ℂ ep j)}

lemma isOpenCover_W_ℂ_nonempty (ep : ExtParams P 𝔫 cl) :
    iSup (fun j : ExtNonemptyIdx ep ↦ W_ℂ ep j.1) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hcov : ⨆ j : ExtIndex ep, W_ext ep j = ⊤ := (isOpenCover_W_ext ep).iSup_eq_top
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp ((hcov ▸ Opens.mem_top (pY0ℂ ep x)) :
    pY0ℂ ep x ∈ ⨆ j, W_ext ep j)
  exact Opens.mem_iSup.mpr ⟨⟨j, ⟨⟨x, hj⟩⟩⟩, hj⟩

/-- Open analytic domain `V_chart ep j = {z ∈ halfSpaceSet F | h_j(z) ≠ 0}`. -/
def V_chart (ep : ExtParams P 𝔫 cl) (j : ExtIndex ep) : Set (InfinitePlace F → ℂ) :=
  {z | ∃ _hz : z ∈ halfSpaceSet F,
    (rmExtNullForm ep j).1 (fun p ↦ UpperHalfPlane.ofComplex (z p)) ≠ 0}

lemma V_chart_subset_halfSpaceSet (ep : ExtParams P 𝔫 cl) (j : ExtIndex ep) :
    V_chart ep j ⊆ halfSpaceSet F := fun _ h ↦ h.1

lemma isOpen_V_chart (ep : ExtParams P 𝔫 cl) (j : ExtIndex ep) :
    IsOpen (V_chart ep j) := by
  rw [isOpen_iff_mem_nhds]
  intro z₀ ⟨hz₀, hj₀⟩
  have hcont : ContinuousAt
      (fun z : InfinitePlace F → ℂ ↦
        (rmExtNullForm ep j).1 (fun p ↦ UpperHalfPlane.ofComplex (z p))) z₀ :=
    ((rmExtNullForm ep j).2 z₀ hz₀).differentiableAt (isOpen_halfSpaceSet.mem_nhds hz₀)
      |>.continuousAt
  filter_upwards [isOpen_halfSpaceSet.mem_nhds hz₀, hcont.eventually_ne hj₀] with z hz hj
  exact ⟨hz, hj⟩

/-- Complex `Spec ℂ`-point of `C_ext_ℂ ep` lying over `(C_ext_O ep).point τ_z`. -/
def ptC_of_V_chart (ep : ExtParams P 𝔫 cl) (z : InfinitePlace F → ℂ) :
    Spec (.of ℂ) ⟶ C_ext_ℂ ep :=
  pullback.lift ((C_ext_O ep).point (fun p ↦ UpperHalfPlane.ofComplex (z p))).left
    (𝟙 (Spec (.of ℂ))) (by rw [Category.id_comp, Over.w]; rfl)

@[reassoc (attr := simp)]
lemma ptC_of_V_chart_fst (ep : ExtParams P 𝔫 cl) (z : InfinitePlace F → ℂ) :
    ptC_of_V_chart ep z ≫ pC_extℂ ep =
      ((C_ext_O ep).point (fun p ↦ UpperHalfPlane.ofComplex (z p))).left :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma ptC_of_V_chart_snd (ep : ExtParams P 𝔫 cl) (z : InfinitePlace F → ℂ) :
    ptC_of_V_chart ep z ≫ sC_extℂ ep = 𝟙 (Spec (.of ℂ)) :=
  pullback.lift_snd _ _ _

lemma ptC_of_V_chart_landsIn (ep : ExtParams P 𝔫 cl) (j : ExtIndex ep)
    {z : InfinitePlace F → ℂ} (hz : z ∈ V_chart ep j) :
    LandsIn (ptC_of_V_chart ep z) (V_ℂ ep j) := by
  rw [V_ℂ, landsIn_preimage]
  change LandsIn (ptC_of_V_chart ep z ≫ pC_extℂ ep) (V_O ep j)
  rw [ptC_of_V_chart_fst]
  have hcoords : (rmExtBundle (C_ext_O ep)).IsHomogeneousCoords
      ((C_ext_O ep).point (fun p ↦ UpperHalfPlane.ofComplex (z p))).left
      (rmExtNullCoords ep (fun p ↦ UpperHalfPlane.ofComplex (z p))) := by
    dsimp only [rmExtBundle]
    rw [New.LineBundle.IsHomogeneousCoords.pull_iff, ← Over.comp_left,
      (C_ext_O ep).point_comp_proj]
    exact rmExtNullCoordPoint_isHomogeneousCoords ep (ιO_ext ep) _
  exact (hcoords.landsIn_iff_isUnit j).mpr hz.2.isUnit

lemma rmExtNullForm_ne_zero_of_nonempty_V_O (ep : ExtParams P 𝔫 cl) (j : ExtIndex ep)
    (hV : Nonempty (V_O ep j)) : rmExtNullForm ep j ≠ 0 := by
  obtain ⟨y, hy⟩ := hV
  have hdense : Dense (Set.range fun τ : HilbertHalfSpace F ↦
      ((C_ext_O ep).point τ).left (closedPoint ℂ)) :=
    dense_iff_closure_eq.mpr (C_ext_O ep).isSeparatingFamily.2.closure_range
  obtain ⟨_, hτV, τ, rfl⟩ := hdense.inter_open_nonempty (V_O ep j : Set _)
    (V_O ep j).isOpen ⟨y, hy⟩
  have hlands : LandsIn ((C_ext_O ep).point τ).left (V_O ep j) := landsIn_iff_mem.mpr hτV
  have hcoords : (rmExtBundle (C_ext_O ep)).IsHomogeneousCoords
      ((C_ext_O ep).point τ).left (rmExtNullCoords ep τ) := by
    dsimp only [rmExtBundle]
    rw [New.LineBundle.IsHomogeneousCoords.pull_iff, ← Over.comp_left, (C_ext_O ep).point_comp_proj]
    exact rmExtNullCoordPoint_isHomogeneousCoords ep (ιO_ext ep) τ
  have hu := (hcoords.landsIn_iff_isUnit j).mp hlands
  intro h0
  apply hu.ne_zero
  exact congrArg (fun g : HolomorphicHalfSpaceRing F ↦ g.1 τ) h0

lemma nonempty_V_O_of_nonempty_W_ℂ (ep : ExtParams P 𝔫 cl) (j : ExtIndex ep)
    (hW : Nonempty (W_ℂ ep j)) : Nonempty (V_O ep j) := by
  obtain ⟨x, hx⟩ := hW
  refine ⟨⟨pC_extℂ ep (ν0ℂ ep x), ?_⟩⟩
  rw [W_ℂ_eq_preimage_V_ℂ] at hx
  exact hx

lemma nonEmpty_V_chart_of_nonempty_W_ℂ (ep : ExtParams P 𝔫 cl) (j : ExtIndex ep)
    (hW : Nonempty (W_ℂ ep j)) : (V_chart ep j).Nonempty := by
  have hne : rmExtNullForm ep j ≠ 0 :=
    rmExtNullForm_ne_zero_of_nonempty_V_O ep j (nonempty_V_O_of_nonempty_W_ℂ ep j hW)
  have hfun : (rmExtNullForm ep j).1 ≠ 0 := fun h0 ↦ hne (Subtype.ext h0)
  obtain ⟨τ, hτ⟩ := Function.ne_iff.mp hfun
  refine ⟨fun p ↦ (τ p : ℂ), fun p ↦ (τ p).im_pos, ?_⟩
  have heq : (fun p ↦ UpperHalfPlane.ofComplex ((τ p : ℂ))) = τ :=
    funext fun p ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ p).im_pos
  rwa [heq]

lemma y0BaseMap_W0_injective (ep : ExtParams P 𝔫 cl) :
    Function.Injective (y0BaseMap ep (W0_ext ep)) := fun a b hab ↦ by
  have hq := congrArg (qO_V0_ext ep) hab
  change qO_V0_ext ep (((sY0Ext (C_ext_O ep)).appLE ⊤ (W0_ext ep) le_top).hom
      ((Scheme.ΓSpecIso (.of (O_ext ep))).inv a)) =
    qO_V0_ext ep (((sY0Ext (C_ext_O ep)).appLE ⊤ (W0_ext ep) le_top).hom
      ((Scheme.ΓSpecIso (.of (O_ext ep))).inv b)) at hq
  rw [qO_V0_ext_base, qO_V0_ext_base] at hq
  have hc := congrArg (fun x : Q0_ext ep ↦ x.1.coeff (PosSupport.zero (rmExtQLattice ep))) hq
  change (if PosSupport.zero (rmExtQLattice ep) = PosSupport.zero (rmExtQLattice ep) then a else 0) =
    (if PosSupport.zero (rmExtQLattice ep) = PosSupport.zero (rmExtQLattice ep) then b else 0) at hc
  simpa using hc

lemma W_ℂ_zero_nonempty (ep : ExtParams P 𝔫 cl) :
    Nonempty (W_ℂ ep (Sum.inl (Sum.inl 0))) := by
  let K := K_ext ep
  let _ : Algebra (O_ext ep) K := inferInstance
  let _ : Algebra K ℂ := (IsFractionRing.lift (hιO_ext ep)).toAlgebra
  have : IsScalarTower (O_ext ep) K ℂ := IsScalarTower.of_algebraMap_eq fun o ↦
    (IsFractionRing.lift_algebraMap (hιO_ext ep) o).symm
  have : Module.Flat (O_ext ep) K := IsLocalization.flat K (O_ext ep)⁰
  have : Module.Flat K ℂ := inferInstance
  have hFlatC : Module.Flat (O_ext ep) ℂ := Module.Flat.trans (O_ext ep) K ℂ
  let _ := openAlgebraO (sY0Ext (C_ext_O ep)) (W0_ext ep)
  let _ := bcOpenAlgebraO (sY0Ext (C_ext_O ep)) ℂ (W_ℂ ep (Sum.inl (Sum.inl 0)))
  let e_tens := pullbackTensorEquivOfIsAffineOpen (s := sY0Ext (C_ext_O ep)) (R' := ℂ)
    (isAffineOpen_W_ext ep (Sum.inl (Sum.inl 0)))
  let inc : O_ext ep →ₗ[O_ext ep] Γ(Y0Ext_O ep, W0_ext ep) :=
    { toFun := y0BaseMap ep (W0_ext ep)
      map_add' := map_add _
      map_smul' r x := by
        change y0BaseMap ep (W0_ext ep) (r * x) = r • y0BaseMap ep (W0_ext ep) x
        rw [map_mul, Algebra.smul_def]; rfl }
  have hinc_inj : Function.Injective (LinearMap.rTensor ℂ inc) :=
    Module.Flat.rTensor_preserves_injective_linearMap inc (y0BaseMap_W0_injective ep)
  have hne01 : (1 : Γ(Y0Ext_O ep, W0_ext ep) ⊗[O_ext ep] ℂ) ≠ 0 := fun h0 ↦ by
    have h1 : (LinearMap.rTensor ℂ inc) ((1 : O_ext ep) ⊗ₜ[O_ext ep] (1 : ℂ)) =
        (LinearMap.rTensor ℂ inc) 0 := by
      rw [map_zero, LinearMap.rTensor_tmul]
      change y0BaseMap ep (W0_ext ep) 1 ⊗ₜ[O_ext ep] (1 : ℂ) = 0
      rw [map_one]
      simpa [Algebra.TensorProduct.one_def] using h0
    have h2 := hinc_inj h1
    let lid : O_ext ep ⊗[O_ext ep] ℂ →ₗ[O_ext ep] ℂ := (TensorProduct.lid (O_ext ep) ℂ).toLinearMap
    have h3 := congrArg lid h2
    simp [lid] at h3
  have : Nontrivial Γ(Y0ℂ (C_ext_O ep), W_ℂ ep (Sum.inl (Sum.inl 0))) :=
    ⟨⟨e_tens 1, e_tens 0, fun h ↦ hne01 (e_tens.injective h)⟩⟩
  obtain ⟨q⟩ := (inferInstance : Nonempty (PrimeSpectrum Γ(Y0ℂ (C_ext_O ep), W_ℂ ep (Sum.inl (Sum.inl 0)))))
  exact ⟨⟨(isAffineOpen_W_ℂ ep (Sum.inl (Sum.inl 0))).fromSpec q,
    by rw [← SetLike.mem_coe, ← (isAffineOpen_W_ℂ ep (Sum.inl (Sum.inl 0))).range_fromSpec]; exact ⟨q, rfl⟩⟩⟩

lemma V_chart_zero_nonempty (ep : ExtParams P 𝔫 cl) :
    (V_chart ep (Sum.inl (Sum.inl 0))).Nonempty :=
  nonEmpty_V_chart_of_nonempty_W_ℂ ep _ (W_ℂ_zero_nonempty ep)

end ChartSetup

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
