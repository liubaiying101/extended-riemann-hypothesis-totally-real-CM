module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.OrbitSecEvalProps
public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.OrbitSecEvalRing
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.OrbitGenericPt
import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.OrbitLocCompat
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Complex Uniformisation Lift to `yOrbμ` and `yOrbAbelianOpenμ` (`GlobalEval/OrbitLift`)

Glues `yOrbSecEvalHom` across affine opens `U_Z ⊆ orbitBaseScheme M 𝔫 c₀` to define:
1. `yOrbComplexPt M 𝔫 c₀ : HilbertHalfSpace F → (Spec (.of ℂ) ⟶ yOrbμ M 𝔫 c₀)`, satisfying
   - `yOrbComplexPt_toBase`: projects to `orbitBasePt M 𝔫 c₀ τ`,
   - `yOrbComplexPt_base`: lies over `Spec.map M.ιO`,
   - `yOrbComplexPt_tau`: recovers `yOrbPtμ M 𝔫 c₀` at `orbitTwistedTau M 𝔫 c₀`,
   - `yOrbComplexPt_landsIn_abelianOpen`: lands in `yOrbAbelianOpenμ M 𝔫 c₀`,
   - `holomorphicAt_yOrbComplexPt`: holomorphic on `halfSpaceSet F`,
   - `yOrbComplexPt_act` and `yOrbComplexPt_orbitCore`: `OrbitG0`-equivariant & `orbitCore`-invariant.
2. `yOrbAbelianComplexPt M 𝔫 c₀ : HilbertHalfSpace F → (Spec (.of ℂ) ⟶ (yOrbAbelianOpenμ M 𝔫 c₀).toScheme)`
   with all lifted properties.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter Limits NumberField NumberField.InfinitePlace
  Over TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields Topology
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
  New New.PointFn New.Variety
open scoped Classical nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval

section OrbitLift

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
  (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)

/-- Auxiliary point on `yOrbμ M 𝔫 c₀` constructed on a chosen affine open `U_Z` containing
`orbitBasePt M 𝔫 c₀ τ`. -/
def yOrbComplexPtOn {U_Z : (orbitBaseScheme M 𝔫 c₀).Opens} [Nonempty U_Z] (hU_Z : IsAffineOpen U_Z)
    (τ : HilbertHalfSpace F) (hτZ : LandsIn (orbitBasePt M 𝔫 c₀ τ) U_Z) :
    Spec (.of ℂ) ⟶ yOrbμ M 𝔫 c₀ :=
  haveI : IsFinite (yOrbToBaseμ M 𝔫 c₀) := isFinite_yOrbToBaseμ M 𝔫 c₀
  Spec.map (CommRingCat.ofHom (yOrbSecEvalHom M 𝔫 c₀ U_Z hU_Z τ hτZ)) ≫
    (hU_Z.preimage (yOrbToBaseμ M 𝔫 c₀)).fromSpec

private lemma yOrbComplexPtOn_eq_of_le {U_Z' U_Z : (orbitBaseScheme M 𝔫 c₀).Opens}
    [Nonempty U_Z'] [Nonempty U_Z] (hU_Z' : IsAffineOpen U_Z') (hU_Z : IsAffineOpen U_Z)
    (hle : U_Z' ≤ U_Z) (τ : HilbertHalfSpace F) (hτZ' : LandsIn (orbitBasePt M 𝔫 c₀ τ) U_Z') :
    yOrbComplexPtOn M 𝔫 c₀ hU_Z' τ hτZ' = yOrbComplexPtOn M 𝔫 c₀ hU_Z τ (hτZ'.mono hle) := by
  have : IsFinite (yOrbToBaseμ M 𝔫 c₀) := isFinite_yOrbToBaseμ M 𝔫 c₀
  have hW' : IsAffineOpen (yOrbToBaseμ M 𝔫 c₀ ⁻¹ᵁ U_Z') := hU_Z'.preimage (yOrbToBaseμ M 𝔫 c₀)
  have hW : IsAffineOpen (yOrbToBaseμ M 𝔫 c₀ ⁻¹ᵁ U_Z) := hU_Z.preimage (yOrbToBaseμ M 𝔫 c₀)
  have hWle : yOrbToBaseμ M 𝔫 c₀ ⁻¹ᵁ U_Z' ≤ yOrbToBaseμ M 𝔫 c₀ ⁻¹ᵁ U_Z :=
    Scheme.Hom.preimage_mono (yOrbToBaseμ M 𝔫 c₀) hle
  have h1 : LandsIn (yOrbComplexPtOn M 𝔫 c₀ hU_Z' τ hτZ') (yOrbToBaseμ M 𝔫 c₀ ⁻¹ᵁ U_Z) :=
    (landsIn_fromSpec hW' _).mono hWle
  have h2 : LandsIn (yOrbComplexPtOn M 𝔫 c₀ hU_Z τ (hτZ'.mono hle)) (yOrbToBaseμ M 𝔫 c₀ ⁻¹ᵁ U_Z) :=
    landsIn_fromSpec hW _
  refine point_eq_of_ofSection_eq hW h1 h2 fun b ↦ ?_
  dsimp only [yOrbComplexPtOn]
  rw [← ofSection_map (s := b) (i := (homOfLE hWle).op) (landsIn_fromSpec hW' _),
    ofSection_map_fromSpec hW', ofSection_map_fromSpec hW]
  exact yOrbSecEvalHom_res M 𝔫 c₀ hU_Z' hU_Z hle hτZ' b

private lemma yOrbComplexPtOn_indep {U₁ U₂ : (orbitBaseScheme M 𝔫 c₀).Opens}
    [Nonempty U₁] [Nonempty U₂] (hU₁ : IsAffineOpen U₁) (hU₂ : IsAffineOpen U₂)
    (τ : HilbertHalfSpace F) (h₁ : LandsIn (orbitBasePt M 𝔫 c₀ τ) U₁)
    (h₂ : LandsIn (orbitBasePt M 𝔫 c₀ τ) U₂) :
    yOrbComplexPtOn M 𝔫 c₀ hU₁ τ h₁ = yOrbComplexPtOn M 𝔫 c₀ hU₂ τ h₂ := by
  obtain ⟨U', hU', hmem, hsub⟩ := exists_isAffineOpen_mem_and_subset (U := U₁ ⊓ U₂)
    ⟨landsIn_iff_mem.mp h₁, landsIn_iff_mem.mp h₂⟩
  have : Nonempty U' := ⟨⟨_, hmem⟩⟩
  have hτ' : LandsIn (orbitBasePt M 𝔫 c₀ τ) U' := landsIn_iff_mem.mpr hmem
  exact (yOrbComplexPtOn_eq_of_le M 𝔫 c₀ hU' hU₁ (hsub.trans inf_le_left) τ hτ').symm.trans
    (yOrbComplexPtOn_eq_of_le M 𝔫 c₀ hU' hU₂ (hsub.trans inf_le_right) τ hτ')

/-- Global holomorphic complex uniformisation map `ℍ^F → yOrbμ(ℂ)`. -/
def yOrbComplexPt (τ : HilbertHalfSpace F) : Spec (.of ℂ) ⟶ yOrbμ M 𝔫 c₀ :=
  let ex := exists_isAffineOpen_landsIn (orbitBasePt M 𝔫 c₀ τ)
  letI : Nonempty ex.choose := ⟨⟨_, landsIn_iff_mem.mp ex.choose_spec.2⟩⟩
  yOrbComplexPtOn M 𝔫 c₀ ex.choose_spec.1 τ ex.choose_spec.2

theorem yOrbComplexPt_eq_on {U_Z : (orbitBaseScheme M 𝔫 c₀).Opens} [Nonempty U_Z]
    (hU_Z : IsAffineOpen U_Z) (τ : HilbertHalfSpace F)
    (hτZ : LandsIn (orbitBasePt M 𝔫 c₀ τ) U_Z) :
    yOrbComplexPt M 𝔫 c₀ τ = yOrbComplexPtOn M 𝔫 c₀ hU_Z τ hτZ := by
  let ex := exists_isAffineOpen_landsIn (orbitBasePt M 𝔫 c₀ τ)
  have : Nonempty ex.choose := ⟨⟨_, landsIn_iff_mem.mp ex.choose_spec.2⟩⟩
  exact yOrbComplexPtOn_indep M 𝔫 c₀ ex.choose_spec.1 hU_Z τ ex.choose_spec.2 hτZ

theorem landsIn_yOrbComplexPt_preimage {U_Z : (orbitBaseScheme M 𝔫 c₀).Opens} [Nonempty U_Z]
    (hU_Z : IsAffineOpen U_Z) {τ : HilbertHalfSpace F}
    (hτZ : LandsIn (orbitBasePt M 𝔫 c₀ τ) U_Z) :
    LandsIn (yOrbComplexPt M 𝔫 c₀ τ) (yOrbToBaseμ M 𝔫 c₀ ⁻¹ᵁ U_Z) := by
  have : IsFinite (yOrbToBaseμ M 𝔫 c₀) := isFinite_yOrbToBaseμ M 𝔫 c₀
  rw [yOrbComplexPt_eq_on M 𝔫 c₀ hU_Z τ hτZ, yOrbComplexPtOn]
  exact landsIn_fromSpec (hU_Z.preimage (yOrbToBaseμ M 𝔫 c₀)) _

theorem ofSection_yOrbComplexPt {U_Z : (orbitBaseScheme M 𝔫 c₀).Opens} [Nonempty U_Z]
    (hU_Z : IsAffineOpen U_Z) {τ : HilbertHalfSpace F}
    (hτZ : LandsIn (orbitBasePt M 𝔫 c₀ τ) U_Z)
    (b : Γ(yOrbμ M 𝔫 c₀, yOrbToBaseμ M 𝔫 c₀ ⁻¹ᵁ U_Z)) :
    PointFn.ofSection b (.of ℂ) (yOrbComplexPt M 𝔫 c₀ τ) =
      yOrbSecEvalHom M 𝔫 c₀ U_Z hU_Z τ hτZ b := by
  have : IsFinite (yOrbToBaseμ M 𝔫 c₀) := isFinite_yOrbToBaseμ M 𝔫 c₀
  rw [yOrbComplexPt_eq_on M 𝔫 c₀ hU_Z τ hτZ, yOrbComplexPtOn,
    ofSection_map_fromSpec (hU_Z.preimage (yOrbToBaseμ M 𝔫 c₀))]
  rfl

theorem yOrbComplexPt_toBase (τ : HilbertHalfSpace F) :
    yOrbComplexPt M 𝔫 c₀ τ ≫ yOrbToBaseμ M 𝔫 c₀ = orbitBasePt M 𝔫 c₀ τ := by
  obtain ⟨U_Z, hU_Z, hτZ⟩ := exists_isAffineOpen_landsIn (orbitBasePt M 𝔫 c₀ τ)
  have : Nonempty U_Z := ⟨⟨_, landsIn_iff_mem.mp hτZ⟩⟩
  have hY : LandsIn (yOrbComplexPt M 𝔫 c₀ τ) (yOrbToBaseμ M 𝔫 c₀ ⁻¹ᵁ U_Z) :=
    landsIn_yOrbComplexPt_preimage M 𝔫 c₀ hU_Z hτZ
  have hL : LandsIn (yOrbComplexPt M 𝔫 c₀ τ ≫ yOrbToBaseμ M 𝔫 c₀) U_Z :=
    landsIn_preimage.mp hY
  refine point_eq_of_ofSection_eq hU_Z hL hτZ fun a ↦ ?_
  have h_app : (yOrbToBaseμ M 𝔫 c₀).app U_Z =
      (yOrbToBaseμ M 𝔫 c₀).appLE U_Z (yOrbToBaseμ M 𝔫 c₀ ⁻¹ᵁ U_Z) le_rfl := by
    dsimp only [Scheme.Hom.appLE]
    rw [Subsingleton.elim (homOfLE (le_rfl : yOrbToBaseμ M 𝔫 c₀ ⁻¹ᵁ U_Z ≤ _)) (𝟙 _), op_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
  rw [← ofSection_appLE (x := yOrbComplexPt M 𝔫 c₀ τ) (yOrbToBaseμ M 𝔫 c₀) le_rfl a hY,
    ← h_app, ofSection_yOrbComplexPt M 𝔫 c₀ hU_Z hτZ]
  exact yOrbSecEvalHom_app M 𝔫 c₀ U_Z hU_Z τ hτZ a

theorem yOrbComplexPt_base (τ : HilbertHalfSpace F) :
    yOrbComplexPt M 𝔫 c₀ τ ≫ yOrbBaseμ M 𝔫 c₀ = Spec.map (CommRingCat.ofHom M.ιO) := by
  change yOrbComplexPt M 𝔫 c₀ τ ≫ yOrbToBaseμ M 𝔫 c₀ ≫ (orbitBaseClosure M 𝔫 c₀).scheme.hom = _
  rw [← Category.assoc, yOrbComplexPt_toBase]
  exact Over.w ((orbitBaseClosure M 𝔫 c₀).point τ)

theorem yOrbComplexPt_tau :
    yOrbComplexPt M 𝔫 c₀ (orbitTwistedTau M 𝔫 c₀) = yOrbPtμ M 𝔫 c₀ := by
  have : IsFinite (yOrbToBaseμ M 𝔫 c₀) := isFinite_yOrbToBaseμ M 𝔫 c₀
  obtain ⟨U_Z, hU_Z, hτZ⟩ := exists_isAffineOpen_landsIn (orbitBasePt M 𝔫 c₀ (orbitTwistedTau M 𝔫 c₀))
  have : Nonempty U_Z := ⟨⟨_, landsIn_iff_mem.mp hτZ⟩⟩
  have h1 := landsIn_yOrbComplexPt_preimage M 𝔫 c₀ hU_Z hτZ
  have h2 : LandsIn (yOrbPtμ M 𝔫 c₀) (yOrbToBaseμ M 𝔫 c₀ ⁻¹ᵁ U_Z) :=
    landsIn_preimage.mpr (by rw [yOrbPtμ_toBase]; exact hτZ)
  refine point_eq_of_ofSection_eq (hU_Z.preimage (yOrbToBaseμ M 𝔫 c₀)) h1 h2 fun b ↦ ?_
  rw [ofSection_yOrbComplexPt M 𝔫 c₀ hU_Z hτZ b]
  exact yOrbSecEvalHom_at_tau M 𝔫 c₀ U_Z hU_Z hτZ b

theorem yOrbComplexPt_landsIn_abelianOpen (τ : HilbertHalfSpace F) :
    LandsIn (yOrbComplexPt M 𝔫 c₀ τ) (yOrbAbelianOpenμ M 𝔫 c₀) := by
  refine landsIn_iff_mem.mpr ?_
  rw [yOrbAbelianOpenμ_eq_preimage, Scheme.Hom.mem_preimage]
  change yOrbToBaseμ M 𝔫 c₀ (yOrbComplexPt M 𝔫 c₀ τ specCPt) ∈ orbitBaseAbelianOpen M 𝔫 c₀
  rw [← Scheme.Hom.comp_apply, yOrbComplexPt_toBase, mem_orbitBaseAbelianOpen_iff]
  intro j
  let c_q := orbitClass 𝔫 c₀ j.2
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, ReducedClosure.point_comp_proj]
  change ((M.C0_aug c_q).point (orbitElem M 𝔫 c₀ j.1 j.2 • τ)).left specCPt ∈
    rmAugCuspLocusCompl (M.C0_aug c_q)
  rw [← rmAugNullMapToC0_comp_ηU (M.X c_q) (M.C0_aug c_q), Scheme.Hom.comp_apply]
  change ((M.C0_aug c_q).proj ()).left (rmAugNullMapToC0 (M.X c_q) (M.C0_aug c_q) _) ∉
    rmAugCuspCharLocus M.OGlob _
  rw [← Scheme.Hom.comp_apply, rmAugNullMapToC0_comp_proj]
  exact rmAugNullMap_disjoint_rmAugCuspCharLocus (M.X c_q) _

theorem holomorphicAt_yOrbComplexPt {z₀ : InfinitePlace F → ℂ} (hz₀ : z₀ ∈ halfSpaceSet F) :
    New.HolomorphicAt
      (fun z ↦ yOrbComplexPt M 𝔫 c₀ (fun w ↦ UpperHalfPlane.ofComplex (z w))) z₀ := by
  have : IsFinite (yOrbToBaseμ M 𝔫 c₀) := isFinite_yOrbToBaseμ M 𝔫 c₀
  let τ₀ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z₀ w)
  obtain ⟨U_Z, hU_Z, hτZ⟩ := exists_isAffineOpen_landsIn (orbitBasePt M 𝔫 c₀ τ₀)
  have : Nonempty U_Z := ⟨⟨_, landsIn_iff_mem.mp hτZ⟩⟩
  obtain ⟨U_V, hU_V, hτV_mem, hUV⟩ := exists_isAffineOpen_mem_and_subset
    (U := (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left ⁻¹ᵁ U_Z)
    (landsIn_iff_mem.mp (landsIn_orbitK1ToBase_preimage M 𝔫 c₀ U_Z hτZ))
  have : Nonempty U_V := ⟨⟨_, hτV_mem⟩⟩
  let Ω := orbitK1HalfSpaceDomain M 𝔫 c₀ U_V
  have hΩ_open : IsOpen Ω := isOpen_orbitK1HalfSpaceDomain M 𝔫 c₀ U_V
  have hz₀_Ω : z₀ ∈ Ω := ⟨hz₀, landsIn_iff_mem.mpr hτV_mem⟩
  have h_near : ∀ᶠ z in 𝓝 z₀,
      LandsIn (yOrbComplexPt M 𝔫 c₀ (fun w ↦ UpperHalfPlane.ofComplex (z w)))
        (yOrbToBaseμ M 𝔫 c₀ ⁻¹ᵁ U_Z) := by
    filter_upwards [hΩ_open.mem_nhds hz₀_Ω] with z hz
    have hτzZ : LandsIn (orbitBasePt M 𝔫 c₀ (fun w ↦ UpperHalfPlane.ofComplex (z w))) U_Z := by
      have h1 := congrArg Over.Hom.left (orbitK1ToBase_point M 𝔫 c₀ (muLine P 𝔫)
        (fun w ↦ UpperHalfPlane.ofComplex (z w)))
      change orbitK1Pt M 𝔫 c₀ _ ≫ (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left =
        orbitBasePt M 𝔫 c₀ _ at h1
      rw [← h1]; exact landsIn_preimage.mp (hz.2.mono hUV)
    exact landsIn_yOrbComplexPt_preimage M 𝔫 c₀ hU_Z hτzZ
  refine New.HasGermAt.of_affine (hU_Z.preimage (yOrbToBaseμ M 𝔫 c₀)) h_near fun b ↦ ?_
  set ex := exists_yOrbSecEval_local M 𝔫 c₀ U_Z hU_Z U_V hU_V hUV b
  have hanal : AnalyticAt ℂ ex.choose z₀ :=
    ex.choose_spec.1.analyticAt_of_finiteDimensional (hΩ_open.mem_nhds hz₀_Ω)
  refine hanal.congr ?_
  filter_upwards [hΩ_open.mem_nhds hz₀_Ω] with z hz
  let τ' : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
  have hτ'Z : LandsIn (orbitBasePt M 𝔫 c₀ τ') U_Z := by
    have h1 := congrArg Over.Hom.left (orbitK1ToBase_point M 𝔫 c₀ (muLine P 𝔫) τ')
    change orbitK1Pt M 𝔫 c₀ τ' ≫ (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left =
      orbitBasePt M 𝔫 c₀ τ' at h1
    rw [← h1]; exact landsIn_preimage.mp (hz.2.mono hUV)
  have hz_eq : (fun w ↦ (τ' w : ℂ)) = z :=
    funext fun w ↦ congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (hz.1 w))
  rw [ofSection_yOrbComplexPt M 𝔫 c₀ hU_Z hτ'Z b]
  change ex.choose z = yOrbSecEval M 𝔫 c₀ U_Z hU_Z b τ' hτ'Z
  rw [yOrbSecEval_eq_local M 𝔫 c₀ U_Z hU_Z U_V hU_V hUV b hz.2 hτ'Z, hz_eq]

theorem yOrbComplexPt_act (h : OrbitG0 M 𝔫 c₀) (τ : HilbertHalfSpace F) :
    yOrbComplexPt M 𝔫 c₀ τ ≫ (yOrbActμ M 𝔫 c₀ h).asIso.hom =
      yOrbComplexPt M 𝔫 c₀ ((orbitG0Rep M 𝔫 c₀ h : GL (Fin 2) F) • τ) := by
  have : IsFinite (yOrbToBaseμ M 𝔫 c₀) := isFinite_yOrbToBaseμ M 𝔫 c₀
  let τ' := (orbitG0Rep M 𝔫 c₀ h : GL (Fin 2) F) • τ
  obtain ⟨U_Z, hU_Z, hτ'Z⟩ := exists_isAffineOpen_landsIn (orbitBasePt M 𝔫 c₀ τ')
  have : Nonempty U_Z := ⟨⟨_, landsIn_iff_mem.mp hτ'Z⟩⟩
  let σZ := (orbitBaseAct M 𝔫 c₀ h).asIso.hom
  let U_Z' := σZ ⁻¹ᵁ U_Z
  have hU_Z' : IsAffineOpen U_Z' := hU_Z.preimage_of_isIso σZ
  have hptZ : orbitBasePt M 𝔫 c₀ τ ≫ σZ = orbitBasePt M 𝔫 c₀ τ' :=
    congrArg Over.Hom.left (orbitBaseActOver_point M 𝔫 c₀ h τ)
  have hτZ' : LandsIn (orbitBasePt M 𝔫 c₀ τ) U_Z' := landsIn_iff_mem.mpr (by
    change σZ (orbitBasePt M 𝔫 c₀ τ specCPt) ∈ U_Z
    rw [← Scheme.Hom.comp_apply, hptZ]; exact landsIn_iff_mem.mp hτ'Z)
  have : Nonempty U_Z' := ⟨⟨_, landsIn_iff_mem.mp hτZ'⟩⟩
  have hL : LandsIn (yOrbComplexPt M 𝔫 c₀ τ ≫ (yOrbActμ M 𝔫 c₀ h).asIso.hom)
      (yOrbToBaseμ M 𝔫 c₀ ⁻¹ᵁ U_Z) :=
    landsIn_preimage.mp ((landsIn_yOrbComplexPt_preimage M 𝔫 c₀ hU_Z' hτZ').mono
      (yOrbToBaseμ_act_preimage_le M 𝔫 c₀ h U_Z))
  have hR := landsIn_yOrbComplexPt_preimage M 𝔫 c₀ hU_Z hτ'Z
  refine point_eq_of_ofSection_eq (hU_Z.preimage (yOrbToBaseμ M 𝔫 c₀)) hL hR fun b ↦ ?_
  rw [← ofSection_appLE (x := yOrbComplexPt M 𝔫 c₀ τ) (yOrbActμ M 𝔫 c₀ h).asIso.hom
      (yOrbToBaseμ_act_preimage_le M 𝔫 c₀ h U_Z) b
      (landsIn_yOrbComplexPt_preimage M 𝔫 c₀ hU_Z' hτZ'),
    ofSection_yOrbComplexPt M 𝔫 c₀ hU_Z' hτZ', ofSection_yOrbComplexPt M 𝔫 c₀ hU_Z hτ'Z b]
  exact yOrbSecEvalHom_act M 𝔫 c₀ h U_Z hU_Z τ hτ'Z b

theorem yOrbComplexPt_orbitCore {γ : diamondOrbitSubgroup P 𝔫 c₀}
    (hγ : γ ∈ orbitCore M 𝔫 c₀) (τ : HilbertHalfSpace F) :
    yOrbComplexPt M 𝔫 c₀ ((γ : GL (Fin 2) F) • τ) = yOrbComplexPt M 𝔫 c₀ τ := by
  have : IsFinite (yOrbToBaseμ M 𝔫 c₀) := isFinite_yOrbToBaseμ M 𝔫 c₀
  obtain ⟨U_Z, hU_Z, hτZ⟩ := exists_isAffineOpen_landsIn (orbitBasePt M 𝔫 c₀ τ)
  have : Nonempty U_Z := ⟨⟨_, landsIn_iff_mem.mp hτZ⟩⟩
  have hpt : orbitBasePt M 𝔫 c₀ ((γ : GL (Fin 2) F) • τ) = orbitBasePt M 𝔫 c₀ τ := by
    have h1 := congrArg Over.Hom.left (orbitK1ToBase_point M 𝔫 c₀ (muLine P 𝔫) ((γ : GL (Fin 2) F) • τ))
    have h2 := congrArg Over.Hom.left (orbitK1ToBase_point M 𝔫 c₀ (muLine P 𝔫) τ)
    change orbitK1Pt M 𝔫 c₀ _ ≫ _ = orbitBasePt M 𝔫 c₀ _ at h1
    change orbitK1Pt M 𝔫 c₀ τ ≫ _ = orbitBasePt M 𝔫 c₀ τ at h2
    rw [← h1, ← h2, orbitK1Pt_orbitCore M 𝔫 c₀ hγ τ]
  have hτZ' : LandsIn (orbitBasePt M 𝔫 c₀ ((γ : GL (Fin 2) F) • τ)) U_Z := by rwa [hpt]
  refine point_eq_of_ofSection_eq (hU_Z.preimage (yOrbToBaseμ M 𝔫 c₀))
    (landsIn_yOrbComplexPt_preimage M 𝔫 c₀ hU_Z hτZ')
    (landsIn_yOrbComplexPt_preimage M 𝔫 c₀ hU_Z hτZ) fun b ↦ ?_
  rw [ofSection_yOrbComplexPt M 𝔫 c₀ hU_Z hτZ' b, ofSection_yOrbComplexPt M 𝔫 c₀ hU_Z hτZ b]
  exact yOrbSecEvalHom_orbitCore M 𝔫 c₀ hγ U_Z hU_Z τ hτZ b

/-! ### Lift to `(yOrbAbelianOpenμ M 𝔫 c₀).toScheme` -/

/-- Complex uniformisation lifted to the open abelian locus `(yOrbAbelianOpenμ M 𝔫 c₀).toScheme`. -/
def yOrbAbelianComplexPt (τ : HilbertHalfSpace F) :
    Spec (.of ℂ) ⟶ (yOrbAbelianOpenμ M 𝔫 c₀).toScheme :=
  IsOpenImmersion.lift (yOrbAbelianOpenμ M 𝔫 c₀).ι (yOrbComplexPt M 𝔫 c₀ τ) (by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι, Subsingleton.elim x specCPt]
    exact landsIn_iff_mem.mp (yOrbComplexPt_landsIn_abelianOpen M 𝔫 c₀ τ))

@[reassoc (attr := simp)]
theorem yOrbAbelianComplexPt_comp_ι (τ : HilbertHalfSpace F) :
    yOrbAbelianComplexPt M 𝔫 c₀ τ ≫ (yOrbAbelianOpenμ M 𝔫 c₀).ι = yOrbComplexPt M 𝔫 c₀ τ :=
  IsOpenImmersion.lift_fac _ _ _

theorem yOrbAbelianComplexPt_tau :
    yOrbAbelianComplexPt M 𝔫 c₀ (orbitTwistedTau M 𝔫 c₀) = yOrbAbelianPtμ M 𝔫 c₀ := by
  rw [← cancel_mono (yOrbAbelianOpenμ M 𝔫 c₀).ι, yOrbAbelianComplexPt_comp_ι,
    yOrbAbelianPtμ_comp_ι]
  exact yOrbComplexPt_tau M 𝔫 c₀

theorem yOrbAbelianComplexPt_act (h : OrbitG0 M 𝔫 c₀) (τ : HilbertHalfSpace F) :
    yOrbAbelianComplexPt M 𝔫 c₀ τ ≫ (yOrbAbelianActμ M 𝔫 c₀ h).asIso.hom =
      yOrbAbelianComplexPt M 𝔫 c₀ ((orbitG0Rep M 𝔫 c₀ h : GL (Fin 2) F) • τ) := by
  rw [← cancel_mono (yOrbAbelianOpenμ M 𝔫 c₀).ι, Category.assoc, yOrbAbelianActμ,
    restrictAction_hom_ι, ← Category.assoc, yOrbAbelianComplexPt_comp_ι,
    yOrbAbelianComplexPt_comp_ι]
  exact yOrbComplexPt_act M 𝔫 c₀ h τ

theorem yOrbAbelianComplexPt_orbitCore {γ : diamondOrbitSubgroup P 𝔫 c₀}
    (hγ : γ ∈ orbitCore M 𝔫 c₀) (τ : HilbertHalfSpace F) :
    yOrbAbelianComplexPt M 𝔫 c₀ ((γ : GL (Fin 2) F) • τ) = yOrbAbelianComplexPt M 𝔫 c₀ τ := by
  rw [← cancel_mono (yOrbAbelianOpenμ M 𝔫 c₀).ι, yOrbAbelianComplexPt_comp_ι,
    yOrbAbelianComplexPt_comp_ι]
  exact yOrbComplexPt_orbitCore M 𝔫 c₀ hγ τ

omit [NumberField.IsTotallyReal F] in
/-- Lifting `HolomorphicAt` along an open immersion `U.ι : U.toScheme ⟶ X`. -/
theorem holomorphicAt_lift_openImmersion {X : Scheme.{0}} {U : X.Opens}
    {φ : (InfinitePlace F → ℂ) → (Spec (.of ℂ) ⟶ U.toScheme)} {z₀ : InfinitePlace F → ℂ}
    (hφ : New.HolomorphicAt (fun z ↦ φ z ≫ U.ι) z₀) : New.HolomorphicAt φ z₀ := by
  have hmem : (φ z₀ ≫ U.ι) specCPt ∈ U := by
    rw [Scheme.Hom.comp_apply]; exact (φ z₀ specCPt).2
  obtain ⟨V_X, hV_X, hmem_V, hVU⟩ := exists_isAffineOpen_mem_and_subset (U := U) hmem
  let V_U : U.toScheme.Opens := U.ι ⁻¹ᵁ V_X
  have hrange : Set.range V_X.ι = Set.range (V_U.ι ≫ U.ι) := by
    ext x; simp only [Scheme.Opens.range_ι, Set.mem_range, Scheme.Hom.comp_apply]
    constructor
    · intro hx; exact ⟨⟨⟨x, hVU hx⟩, hx⟩, rfl⟩
    · rintro ⟨⟨⟨y, hy⟩, hyV⟩, rfl⟩; exact hyV
  let eV : V_X.toScheme ≅ V_U.toScheme := IsOpenImmersion.isoOfRangeEq V_X.ι (V_U.ι ≫ U.ι) hrange
  have hV_U : IsAffineOpen V_U := by
    have : IsAffine V_X.toScheme := hV_X
    change IsAffine V_U.toScheme; exact IsAffine.of_isIso eV.inv
  have hle_range : V_X ≤ U.ι.opensRange := by
    intro x hx; rw [Scheme.Hom.mem_opensRange]; exact ⟨⟨x, hVU hx⟩, rfl⟩
  have : IsIso (U.ι.app V_X) := U.ι.isIso_app V_X hle_range
  have h_near_X : ∀ᶠ z in 𝓝 z₀, LandsIn (φ z ≫ U.ι) V_X :=
    (hφ (isRegularOn_ofSection (0 : Γ(X, V_X))) (landsIn_iff_mem.mpr hmem_V)).1
  have h_near : ∀ᶠ z in 𝓝 z₀, LandsIn (φ z) V_U :=
    h_near_X.mono fun z hz ↦ landsIn_preimage.mpr hz
  refine New.HasGermAt.of_affine hV_U h_near fun s ↦ ?_
  let s_X : Γ(X, V_X) := (asIso (U.ι.app V_X)).inv s
  have hs_app : U.ι.app V_X s_X = s := by
    have := ConcreteCategory.congr_hom (asIso (U.ι.app V_X)).inv_hom_id s
    simpa only [ConcreteCategory.comp_apply, asIso_hom, ConcreteCategory.id_apply] using this
  have hanal : AnalyticAt ℂ (fun z ↦ PointFn.ofSection s_X (.of ℂ) (φ z ≫ U.ι)) z₀ :=
    (hφ (isRegularOn_ofSection s_X) (landsIn_iff_mem.mpr hmem_V)).2
  refine hanal.congr ?_
  filter_upwards [h_near] with z hz
  have h_eq : U.ι.app V_X = U.ι.appLE V_X V_U le_rfl := by
    dsimp only [Scheme.Hom.appLE]
    rw [Subsingleton.elim (homOfLE (le_rfl : V_U ≤ U.ι ⁻¹ᵁ V_X)) (𝟙 _), op_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
  rw [← hs_app, h_eq, ofSection_appLE (x := φ z) U.ι le_rfl s_X hz]

theorem holomorphicAt_yOrbAbelianComplexPt {z₀ : InfinitePlace F → ℂ} (hz₀ : z₀ ∈ halfSpaceSet F) :
    New.HolomorphicAt
      (fun z ↦ yOrbAbelianComplexPt M 𝔫 c₀ (fun w ↦ UpperHalfPlane.ofComplex (z w))) z₀ :=
  holomorphicAt_lift_openImmersion (by
    simpa only [yOrbAbelianComplexPt_comp_ι] using holomorphicAt_yOrbComplexPt M 𝔫 c₀ hz₀)

end OrbitLift

end Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
