module

public import Lib.HilbertModularForms.Geometry.Engine.RMHalfSpaceImmersion
public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.OrbitAbelianMatch
public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.OrbitLift
public import Lib.HilbertModularForms.Silliman.ConstTerm.PiProductAffineHolomorphic
import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.HolomorphicIdentity
import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.ProjIdentity

/-!
# Integral `ℂ`-Closure `yOrbComplexScheme` of `yOrbAbelianComplexPt` (`GlobalEval/OrbitComplexClosure`)

Builds the integral `ℂ`-scheme `yOrbComplexScheme M 𝔫 o` for each `o : OrbitIndex 𝔫` as the
`ReducedClosure` over `Spec (.of M.OGlob)` of the pair `(yOrbAbelianComplexPt, 𝟙 (Spec ℂ))`,
proving holomorphicity, holomorphic immersion, density, and integrality (`IsIntegral`).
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

section OrbitComplexClosure

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
  (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)

/-- Two-factor `Over (Spec M.OGlob)` target: `yOrbAbelianOpenμ` (`false`) and `Spec ℂ` (`true`). -/
def yOrbComplexTarget : Bool → Over (Spec (.of M.OGlob))
  | false => Over.mk ((yOrbAbelianOpenμ M 𝔫 (orbitBaseClass 𝔫 o)).ι ≫
      yOrbBaseμ M 𝔫 (orbitBaseClass 𝔫 o))
  | true => Over.mk (Spec.map (CommRingCat.ofHom M.ιO))

/-- Pair of complex points `(yOrbAbelianComplexPt τ, 𝟙 (Spec ℂ))` over `Spec.map M.ιO`. -/
def yOrbComplexPts :
    (b : Bool) → HilbertHalfSpace F →
      (Over.mk (Spec.map (CommRingCat.ofHom M.ιO)) ⟶ yOrbComplexTarget M 𝔫 o b)
  | false, τ => Over.homMk (yOrbAbelianComplexPt M 𝔫 (orbitBaseClass 𝔫 o) τ) (by
      change yOrbAbelianComplexPt M 𝔫 (orbitBaseClass 𝔫 o) τ ≫
          (yOrbAbelianOpenμ M 𝔫 (orbitBaseClass 𝔫 o)).ι ≫ yOrbBaseμ M 𝔫 (orbitBaseClass 𝔫 o) =
        Spec.map (CommRingCat.ofHom M.ιO)
      rw [← Category.assoc, yOrbAbelianComplexPt_comp_ι, yOrbComplexPt_base])
  | true, _ => Over.homMk (𝟙 (Spec (.of ℂ))) (Category.id_comp _)

/-- Reduced closure of `yOrbComplexPts M 𝔫 o` inside `yOrbAbelianOpenμ ×_{Spec OGlob} Spec ℂ`. -/
def yOrbComplexClosure : ReducedClosure (yOrbComplexPts M 𝔫 o) :=
  Classical.choice inferInstance

/-- Underlying integral `ℂ`-scheme of `yOrbComplexClosure M 𝔫 o`. -/
abbrev yOrbComplexScheme : Scheme.{0} := (yOrbComplexClosure M 𝔫 o).scheme.left

/-- Projection `yOrbComplexScheme M 𝔫 o ⟶ (yOrbAbelianOpenμ M 𝔫 (orbitBaseClass 𝔫 o)).toScheme`. -/
def yOrbComplexProj :
    yOrbComplexScheme M 𝔫 o ⟶ (yOrbAbelianOpenμ M 𝔫 (orbitBaseClass 𝔫 o)).toScheme :=
  ((yOrbComplexClosure M 𝔫 o).proj false).left

/-- Structure morphism `yOrbComplexScheme M 𝔫 o ⟶ Spec (.of ℂ)`. -/
def yOrbComplexBase : yOrbComplexScheme M 𝔫 o ⟶ Spec (.of ℂ) :=
  ((yOrbComplexClosure M 𝔫 o).proj true).left

/-- Complex uniformisation point `Spec (.of ℂ) ⟶ yOrbComplexScheme M 𝔫 o` at `τ`. -/
def yOrbComplexPtC (τ : HilbertHalfSpace F) : Spec (.of ℂ) ⟶ yOrbComplexScheme M 𝔫 o :=
  ((yOrbComplexClosure M 𝔫 o).point τ).left

@[reassoc (attr := simp)]
theorem yOrbComplexPtC_proj (τ : HilbertHalfSpace F) :
    yOrbComplexPtC M 𝔫 o τ ≫ yOrbComplexProj M 𝔫 o =
      yOrbAbelianComplexPt M 𝔫 (orbitBaseClass 𝔫 o) τ :=
  congrArg Over.Hom.left ((yOrbComplexClosure M 𝔫 o).point_comp_proj τ false)

@[reassoc (attr := simp)]
theorem yOrbComplexPtC_base (τ : HilbertHalfSpace F) :
    yOrbComplexPtC M 𝔫 o τ ≫ yOrbComplexBase M 𝔫 o = 𝟙 (Spec (.of ℂ)) :=
  congrArg Over.Hom.left ((yOrbComplexClosure M 𝔫 o).point_comp_proj τ true)

theorem yOrbComplexProj_over :
    yOrbComplexProj M 𝔫 o ≫
        (yOrbAbelianOpenμ M 𝔫 (orbitBaseClass 𝔫 o)).ι ≫ yOrbBaseμ M 𝔫 (orbitBaseClass 𝔫 o) =
      yOrbComplexBase M 𝔫 o ≫ Spec.map (CommRingCat.ofHom M.ιO) := by
  have h1 : yOrbComplexProj M 𝔫 o ≫ (yOrbComplexTarget M 𝔫 o false).hom =
      (yOrbComplexClosure M 𝔫 o).scheme.hom :=
    Over.w ((yOrbComplexClosure M 𝔫 o).proj false)
  have h2 : yOrbComplexBase M 𝔫 o ≫ (yOrbComplexTarget M 𝔫 o true).hom =
      (yOrbComplexClosure M 𝔫 o).scheme.hom :=
    Over.w ((yOrbComplexClosure M 𝔫 o).proj true)
  exact h1.trans h2.symm

theorem holomorphicAt_yOrbComplexPtC {z₀ : InfinitePlace F → ℂ} (hz₀ : z₀ ∈ halfSpaceSet F) :
    New.HolomorphicAt
      (fun z ↦ yOrbComplexPtC M 𝔫 o (fun w ↦ UpperHalfPlane.ofComplex (z w))) z₀ := by
  refine holomorphicAt_of_isClosedImmersion_pi M.ιO (yOrbComplexClosure M 𝔫 o).incl
    (fun z ↦ Over.w ((yOrbComplexClosure M 𝔫 o).point (fun w ↦ UpperHalfPlane.ofComplex (z w)))) ?_
  rintro (_ | _)
  · have hproj : (fun z : InfinitePlace F → ℂ ↦
        yOrbComplexPtC M 𝔫 o (fun w ↦ UpperHalfPlane.ofComplex (z w)) ≫
          ((yOrbComplexClosure M 𝔫 o).incl ≫ Pi.π (yOrbComplexTarget M 𝔫 o) false).left) =
        fun z ↦ yOrbAbelianComplexPt M 𝔫 (orbitBaseClass 𝔫 o)
          (fun w ↦ UpperHalfPlane.ofComplex (z w)) := funext fun z ↦
      yOrbComplexPtC_proj M 𝔫 o (fun w ↦ UpperHalfPlane.ofComplex (z w))
    rw [hproj]
    exact holomorphicAt_yOrbAbelianComplexPt M 𝔫 (orbitBaseClass 𝔫 o) hz₀
  · have hconst : (fun z : InfinitePlace F → ℂ ↦
        yOrbComplexPtC M 𝔫 o (fun w ↦ UpperHalfPlane.ofComplex (z w)) ≫
          ((yOrbComplexClosure M 𝔫 o).incl ≫ Pi.π (yOrbComplexTarget M 𝔫 o) true).left) =
        fun _ ↦ 𝟙 (Spec (.of ℂ)) := funext fun z ↦
      yOrbComplexPtC_base M 𝔫 o (fun w ↦ UpperHalfPlane.ofComplex (z w))
    rw [hconst]
    exact HasGermAt.of_affine (isAffineOpen_top (Spec (.of ℂ)))
      (Filter.Eventually.of_forall fun _ ↦ landsIn_top) fun _ ↦ analyticAt_const

/-- `yOrbAbelianComplexPt` is a holomorphic immersion at every `z₀ ∈ halfSpaceSet F`. -/
theorem isHolomorphicImmersionAt_yOrbAbelianComplexPt {z₀ : InfinitePlace F → ℂ}
    (hz₀ : z₀ ∈ halfSpaceSet F) :
    New.IsHolomorphicImmersionAt
      (fun z ↦ yOrbAbelianComplexPt M 𝔫 (orbitBaseClass 𝔫 o) (fun w ↦ UpperHalfPlane.ofComplex (z w)))
      z₀ := by
  let c₀ := orbitBaseClass 𝔫 o
  let j₀ : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫 := (1, 1)
  let c₁ := orbitClass 𝔫 c₀ 1
  let γ := orbitElem M 𝔫 c₀ 1 1
  have hγ_plus : γ ∈ GL2Plus F := by
    dsimp only [γ, orbitElem]; rw [orbitRep_one, one_mul]; exact (orbitG0Rep M 𝔫 c₀ 1).2.1
  refine ⟨holomorphicAt_yOrbAbelianComplexPt M 𝔫 c₀ hz₀, fun v hv ↦ ?_⟩
  have hv_ab := hv.comp_hom (orbToAbelian M 𝔫 o j₀)
  let eFwd : (InfinitePlace F → ℂ) →L[ℂ] (Fin (Module.finrank ℚ F) → ℂ) :=
    ContinuousLinearMap.pi fun k ↦ ContinuousLinearMap.proj (R := ℂ) (rmPlaceEquiv F k)
  let g_fin : (InfinitePlace F → ℂ) → (Fin (Module.finrank ℚ F) → ℂ) :=
    fun z k ↦ ((γ • fun w ↦ UpperHalfPlane.ofComplex (z w)) (rmPlaceEquiv F k) : ℂ)
  let g_inv : (Fin (Module.finrank ℚ F) → ℂ) → (InfinitePlace F → ℂ) :=
    fun w p ↦ ((γ⁻¹ • rmHalfSpaceOfFin w) p : ℂ)
  have hg_an : AnalyticAt ℂ g_fin z₀ :=
    (eFwd.analyticAt _).comp (analyticAt_gl2Plus_mobius hγ_plus hz₀)
  let τ₁ : HilbertHalfSpace F := γ • fun w ↦ UpperHalfPlane.ofComplex (z₀ w)
  have hg_z₀ : g_fin z₀ = rmFinOfHalfSpace τ₁ := rfl
  have h_inv_an : AnalyticAt ℂ g_inv (g_fin z₀) := by
    let eFin : (Fin (Module.finrank ℚ F) → ℂ) →L[ℂ] (InfinitePlace F → ℂ) :=
      ContinuousLinearMap.pi fun p ↦ ContinuousLinearMap.proj (R := ℂ) ((rmPlaceEquiv F).symm p)
    have hmem : eFin (g_fin z₀) ∈ halfSpaceSet F := fun p ↦ by
      change (g_fin z₀ ((rmPlaceEquiv F).symm p)).im > 0
      simp only [g_fin, Equiv.apply_symm_apply]; exact (τ₁ p).im_pos
    exact (analyticAt_gl2Plus_mobius (inv_mem hγ_plus) hmem).comp (eFin.analyticAt (g_fin z₀))
  have h_eq_comp : (fun z ↦ yOrbAbelianComplexPt M 𝔫 c₀ (fun w ↦ UpperHalfPlane.ofComplex (z w)) ≫
        orbToAbelian M 𝔫 o j₀) =
      (fun z ↦ (M.X c₁).ηU (rmHalfSpaceOfFin (g_fin z))) := by
    funext z; rw [yOrbAbelianComplexPt_comp_orbToAbelian]; congr 1
    funext p; dsimp only [rmHalfSpaceOfFin, g_fin]; rw [Equiv.apply_symm_apply]
    exact (UpperHalfPlane.ofComplex_apply_of_im_pos _).symm
  have h_pt_eq : (specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) ≫
        yOrbAbelianComplexPt M 𝔫 c₀ (fun w ↦ UpperHalfPlane.ofComplex (z₀ w))) ≫
        orbToAbelian M 𝔫 o j₀ =
      specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) ≫ (M.X c₁).ηU (rmHalfSpaceOfFin (g_fin z₀)) := by
    rw [Category.assoc]; exact congrArg (specMap _ ≫ ·) (congrFun h_eq_comp z₀)
  rw [h_eq_comp, h_pt_eq] at hv_ab
  have himm := rmHalfSpace_isHolomorphicImmersionAt (P.t c₁) (M.he c₁) odd_one (M.hr c₁)
    (by have := M.hr3 c₁; omega) (M.i c₁) M.ιO (M.X c₁) τ₁
  have hjet := (New.isJet_comp_iff hg_an.differentiableAt.hasFDerivAt (hg_z₀.symm ▸ himm.1)).mp hv_ab
  have hfd_zero : fderiv ℂ g_fin z₀ v = 0 := himm.2 _ (hg_z₀ ▸ hjet)
  have h_left_inv : g_inv ∘ g_fin =ᶠ[𝓝 z₀] id := by
    filter_upwards [isOpen_halfSpaceSet.mem_nhds hz₀] with z hz
    funext p; dsimp only [Function.comp_apply, g_inv, id_eq]
    have hrm : rmHalfSpaceOfFin (g_fin z) = γ • fun w ↦ UpperHalfPlane.ofComplex (z w) := by
      funext q; dsimp only [rmHalfSpaceOfFin, g_fin]; rw [Equiv.apply_symm_apply]
      exact UpperHalfPlane.ofComplex_apply_of_im_pos _
    rw [hrm, ← gl2_mul_smul, inv_mul_cancel, one_smul]
    exact congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (hz p))
  have h_comp_fderiv : (fderiv ℂ g_inv (g_fin z₀)).comp (fderiv ℂ g_fin z₀) =
      ContinuousLinearMap.id ℂ (InfinitePlace F → ℂ) :=
    ((h_inv_an.differentiableAt.hasFDerivAt.comp z₀
      hg_an.differentiableAt.hasFDerivAt).congr_of_eventuallyEq h_left_inv.symm).unique
      (hasFDerivAt_id z₀)
  have hv0 : ((fderiv ℂ g_inv (g_fin z₀)).comp (fderiv ℂ g_fin z₀)) v = v := by
    rw [h_comp_fderiv]; rfl
  rw [← hv0, ContinuousLinearMap.comp_apply, hfd_zero, map_zero]

theorem isHolomorphicImmersionAt_yOrbComplexPtC {z₀ : InfinitePlace F → ℂ}
    (hz₀ : z₀ ∈ halfSpaceSet F) :
    New.IsHolomorphicImmersionAt
      (fun z ↦ yOrbComplexPtC M 𝔫 o (fun w ↦ UpperHalfPlane.ofComplex (z w))) z₀ := by
  refine ⟨holomorphicAt_yOrbComplexPtC M 𝔫 o hz₀, fun v hv ↦ ?_⟩
  have hcomp := hv.comp_hom (yOrbComplexProj M 𝔫 o)
  have hfun : (fun z : InfinitePlace F → ℂ ↦
        yOrbComplexPtC M 𝔫 o (fun w ↦ UpperHalfPlane.ofComplex (z w)) ≫
          yOrbComplexProj M 𝔫 o) =
      fun z : InfinitePlace F → ℂ ↦
        yOrbAbelianComplexPt M 𝔫 (orbitBaseClass 𝔫 o) (fun w ↦ UpperHalfPlane.ofComplex (z w)) :=
    funext fun z ↦ yOrbComplexPtC_proj M 𝔫 o _
  have hpt : (specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) ≫
        yOrbComplexPtC M 𝔫 o (fun w ↦ UpperHalfPlane.ofComplex (z₀ w))) ≫ yOrbComplexProj M 𝔫 o =
      specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) ≫
        yOrbAbelianComplexPt M 𝔫 (orbitBaseClass 𝔫 o) (fun w ↦ UpperHalfPlane.ofComplex (z₀ w)) := by
    rw [Category.assoc, yOrbComplexPtC_proj]
  rw [hfun, hpt] at hcomp
  exact (isHolomorphicImmersionAt_yOrbAbelianComplexPt M 𝔫 o hz₀).2 v hcomp

theorem dense_yOrbComplexPtC :
    Dense (Set.range fun τ : HilbertHalfSpace F ↦ yOrbComplexPtC M 𝔫 o τ specCPt) :=
  (yOrbComplexClosure M 𝔫 o).isSeparatingFamily.2

/-- `yOrbComplexScheme M 𝔫 o` is integral (`IsReduced` + `IrreducibleSpace` from holomorphic density). -/
instance isIntegral_yOrbComplexScheme : AlgebraicGeometry.IsIntegral (yOrbComplexScheme M 𝔫 o) := by
  have hred : IsReduced (yOrbComplexScheme M 𝔫 o) := (yOrbComplexClosure M 𝔫 o).isSeparatingFamily.1
  have hne : Nonempty (yOrbComplexScheme M 𝔫 o) :=
    ⟨yOrbComplexPtC M 𝔫 o (orbitTwistedTau M 𝔫 (orbitBaseClass 𝔫 o)) specCPt⟩
  have hirr : IrreducibleSpace (yOrbComplexScheme M 𝔫 o) := by
    refine irreducibleSpace_of_holomorphicAt_dense isOpen_halfSpaceSet
      ⟨⟨fun _ ↦ Complex.I, fun _ ↦ by simp⟩, isPreconnected_halfSpaceSet⟩
      (fun z hz ↦ holomorphicAt_yOrbComplexPtC M 𝔫 o hz) ?_
    refine (dense_yOrbComplexPtC M 𝔫 o).mono ?_
    rintro _ ⟨τ, rfl⟩
    refine ⟨⟨fun w ↦ (τ w : ℂ), fun w ↦ (τ w).im_pos⟩, ?_⟩
    have hof : (fun w ↦ UpperHalfPlane.ofComplex ((τ w : ℂ))) = τ :=
      funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ w).im_pos
    change yOrbComplexPtC M 𝔫 o (fun w ↦ UpperHalfPlane.ofComplex ((τ w : ℂ))) specCPt = _
    rw [hof]
  exact @AlgebraicGeometry.isIntegral_of_irreducibleSpace_of_isReduced _ hred hirr

end OrbitComplexClosure

end Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
