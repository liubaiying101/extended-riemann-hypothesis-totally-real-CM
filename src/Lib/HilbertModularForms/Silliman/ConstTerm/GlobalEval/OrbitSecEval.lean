module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.HolomorphicExt
public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.HolomorphicIdentity
public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.OrbitLocCompat
public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.OrbitLocEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.OrbitSecToL
import Lib.HilbertModularForms.Geometry.Engine.RMThetaHolomorphic
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Linarith

/-!
# Holomorphic Section Evaluation on `yOrbμ` (`GlobalEval/OrbitSecEval`)

For any nonempty affine open `U_Z ⊆ orbitBaseScheme M 𝔫 c₀` and section `b ∈ Γ(yOrbμ, π⁻¹ U_Z)`,
uses `exists_holomorphic_quot_of_locallyBounded` and `cauchy_root_bound` (from integrality of
`yOrbToBaseμ`) to construct the canonical holomorphic evaluation `yOrbSecEval M 𝔫 c₀ U_Z hU_Z b τ hτZ : ℂ`,
independent of the auxiliary affine chart `U_V ⊆ orbitK1μ`, and compatible with all local
`OrbitK1LocRing ⊗ OrbitEcyc` evaluations.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter Limits NumberField NumberField.InfinitePlace
  Over TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields Topology
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  New New.PointFn
open scoped Classical nonZeroDivisors NumberField TensorProduct Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval

section OrbitSecEval

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
  (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)

/-- Shorthand for `((orbitBaseClosure M 𝔫 c₀).point τ).left`. -/
abbrev orbitBasePt (τ : HilbertHalfSpace F) : Spec (.of ℂ) ⟶ orbitBaseScheme M 𝔫 c₀ :=
  ((orbitBaseClosure M 𝔫 c₀).point τ).left

/-- Open domain in `halfSpaceSet F` where `orbitK1Pt` lands in `U_V`. -/
def orbitK1HalfSpaceDomain (U_V : (orbitK1μ M 𝔫 c₀).Opens) : Set (InfinitePlace F → ℂ) :=
  {z ∈ halfSpaceSet F | LandsIn (orbitK1Pt M 𝔫 c₀ (fun w ↦ UpperHalfPlane.ofComplex (z w))) U_V}

lemma isOpen_orbitK1HalfSpaceDomain (U_V : (orbitK1μ M 𝔫 c₀).Opens) :
    IsOpen (orbitK1HalfSpaceDomain M 𝔫 c₀ U_V) := by
  rw [isOpen_iff_mem_nhds]
  intro z₀ ⟨hz₀, hlands⟩
  have hhol := holomorphicAt_orbitK1Closure_point M 𝔫 c₀ (muLine P 𝔫) hz₀
  have hev := (hhol (isRegularOn_ofSection (0 : Γ(orbitK1μ M 𝔫 c₀, U_V))) hlands).1
  exact Filter.mem_of_superset (Filter.inter_mem (isOpen_halfSpaceSet.mem_nhds hz₀) hev)
    fun z hz ↦ ⟨hz.1, hz.2⟩

/-- Nonvanishing of any nonzero section `d ∈ Γ(orbitK1μ, U_V)` is dense on `orbitK1HalfSpaceDomain`. -/
theorem orbitK1_section_dense_ne_zero (U_V : (orbitK1μ M 𝔫 c₀).Opens) [Nonempty U_V]
    (hU_V : IsAffineOpen U_V) {d : Γ(orbitK1μ M 𝔫 c₀, U_V)} (hd : d ≠ 0)
    {z₀ : InfinitePlace F → ℂ} (hz₀ : z₀ ∈ orbitK1HalfSpaceDomain M 𝔫 c₀ U_V)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ Metric.ball z₀ ε ∩ orbitK1HalfSpaceDomain M 𝔫 c₀ U_V,
      PointFn.ofSection d (.of ℂ)
        (orbitK1Pt M 𝔫 c₀ (fun w ↦ UpperHalfPlane.ofComplex (z w))) ≠ 0 := by
  let : AlgebraicGeometry.IsIntegral (orbitK1μ M 𝔫 c₀) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let V := orbitK1μ M 𝔫 c₀
  let φ : (InfinitePlace F → ℂ) → (Spec (.of ℂ) ⟶ V) :=
    fun z ↦ orbitK1Pt M 𝔫 c₀ (fun w ↦ UpperHalfPlane.ofComplex (z w))
  have hφ : ∀ z ∈ halfSpaceSet F, HolomorphicAt φ z := fun _ hz ↦
    holomorphicAt_orbitK1Closure_point M 𝔫 c₀ (muLine P 𝔫) hz
  let z₁ : InfinitePlace F → ℂ := fun w ↦ (orbitTwistedTau M 𝔫 c₀ w : ℂ)
  have hz₁ : z₁ ∈ halfSpaceSet F := fun w ↦ (orbitTwistedTau M 𝔫 c₀ w).im_pos
  have hz₁_of : (fun w ↦ UpperHalfPlane.ofComplex (z₁ w)) = orbitTwistedTau M 𝔫 c₀ :=
    funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (orbitTwistedTau M 𝔫 c₀ w).im_pos
  have hgen_basic : genericPoint V ∈ V.basicOpen d := by
    have hηV : genericPoint V ∈ U_V := TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem U_V
    have hlands_gen : LandsIn (orbitK1Pt M 𝔫 c₀ (orbitTwistedTau M 𝔫 c₀)) U_V :=
      landsIn_iff_mem.mpr (by rw [orbitK1_point_orbitTwistedTau_genericPoint M 𝔫 c₀]; exact hηV)
    have hd_ne_gen : PointFn.ofSection d (.of ℂ) (orbitK1Pt M 𝔫 c₀ (orbitTwistedTau M 𝔫 c₀)) ≠ 0 := by
      rw [ofSection_eq_genericPtFieldMap (orbitK1_point_orbitTwistedTau_genericPoint M 𝔫 c₀)
        hlands_gen d]
      have : IsFractionRing Γ(V, U_V) V.functionField :=
        functionField_isFractionRing_of_isAffineOpen V U_V hU_V
      have hgerm_ne : (V.germToFunctionField U_V).hom d ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective Γ(V, U_V) V.functionField)).mpr hd
      exact (map_ne_zero_iff _
        (genericPtFieldMap (orbitK1Pt M 𝔫 c₀ (orbitTwistedTau M 𝔫 c₀))
          (orbitK1_point_orbitTwistedTau_genericPoint M 𝔫 c₀)).hom.injective).mpr hgerm_ne
    have hbasic := (landsIn_basicOpen hlands_gen d).mpr (Ne.isUnit hd_ne_gen)
    rw [← orbitK1_point_orbitTwistedTau_genericPoint M 𝔫 c₀]
    exact landsIn_iff_mem.mp hbasic
  have hz₁_not : φ z₁ (IsLocalRing.closedPoint ℂ) ∉ (V.basicOpen d : Set V)ᶜ := by
    rw [Set.notMem_compl_iff]
    change (orbitK1Pt M 𝔫 c₀ (fun w ↦ UpperHalfPlane.ofComplex (z₁ w))) specCPt ∈ V.basicOpen d
    rw [hz₁_of, orbitK1_point_orbitTwistedTau_genericPoint M 𝔫 c₀]
    exact hgen_basic
  obtain ⟨z, ⟨hz_ball, hz_Ω⟩, hz_not⟩ := dense_compl_preimage_isClosed_of_holomorphicAt
    isOpen_halfSpaceSet isConnected_halfSpaceSet hφ (V.basicOpen d).isOpen.isClosed_compl
    hz₁ hz₁_not (Metric.isOpen_ball.inter (isOpen_orbitK1HalfSpaceDomain M 𝔫 c₀ U_V))
    hz₀.1 ⟨Metric.mem_ball_self hε, hz₀⟩
  refine ⟨z, hz_ball, ?_⟩
  have hz_basic : LandsIn (φ z) (V.basicOpen d) := landsIn_iff_mem.mpr (not_not.mp hz_not)
  exact ((landsIn_basicOpen hz_ball.2.2 d).mp hz_basic).ne_zero

/-- Two continuous functions on an open `Ω' ⊆ orbitK1HalfSpaceDomain U_V` agreeing wherever a
nonzero section `d ∈ Γ(V, U_V)` is nonvanishing agree everywhere on `Ω'`. -/
theorem eqOn_of_eqOn_section_ne_zero (U_V : (orbitK1μ M 𝔫 c₀).Opens) [Nonempty U_V]
    (hU_V : IsAffineOpen U_V) {d : Γ(orbitK1μ M 𝔫 c₀, U_V)} (hd : d ≠ 0)
    {Ω' : Set (InfinitePlace F → ℂ)} (hΩ'_open : IsOpen Ω')
    (hΩ'_sub : Ω' ⊆ orbitK1HalfSpaceDomain M 𝔫 c₀ U_V)
    {f₁ f₂ : (InfinitePlace F → ℂ) → ℂ} (hf₁ : ContinuousOn f₁ Ω') (hf₂ : ContinuousOn f₂ Ω')
    (heq : ∀ z ∈ Ω', PointFn.ofSection d (.of ℂ)
        (orbitK1Pt M 𝔫 c₀ (fun w ↦ UpperHalfPlane.ofComplex (z w))) ≠ 0 → f₁ z = f₂ z)
    {z : InfinitePlace F → ℂ} (hz : z ∈ Ω') : f₁ z = f₂ z := by
  refine tendsto_nhds_unique_of_frequently_eq
    (hf₁.continuousAt (hΩ'_open.mem_nhds hz)) (hf₂.continuousAt (hΩ'_open.mem_nhds hz)) ?_
  rw [Filter.frequently_iff]; intro W hW
  obtain ⟨ε, hε, hε_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hW (hΩ'_open.mem_nhds hz))
  obtain ⟨u, hu_mem, hu_ne⟩ := orbitK1_section_dense_ne_zero M 𝔫 c₀ U_V hU_V hd (hΩ'_sub hz) hε
  exact ⟨u, (hε_sub hu_mem.1).1, heq u (hε_sub hu_mem.1).2 hu_ne⟩

/-- Local holomorphic extension of `b ∈ Γ(yOrbμ, π⁻¹ U_Z)` over an affine chart
`U_V ≤ orbitK1ToBase ⁻¹ᵁ U_Z`. -/
theorem exists_yOrbSecEval_local (U_Z : (orbitBaseScheme M 𝔫 c₀).Opens) [Nonempty U_Z]
    (hU_Z : IsAffineOpen U_Z) (U_V : (orbitK1μ M 𝔫 c₀).Opens) [Nonempty U_V]
    (hU_V : IsAffineOpen U_V)
    (hUV : U_V ≤ (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left ⁻¹ᵁ U_Z)
    (b : Γ(yOrbμ M 𝔫 c₀, yOrbToBaseμ M 𝔫 c₀ ⁻¹ᵁ U_Z)) :
    ∃ f : (InfinitePlace F → ℂ) → ℂ,
      DifferentiableOn ℂ f (orbitK1HalfSpaceDomain M 𝔫 c₀ U_V) ∧
      ∃ d : Γ(orbitK1μ M 𝔫 c₀, U_V), d ≠ 0 ∧
        ∀ (τ : HilbertHalfSpace F) (hτV : LandsIn (orbitK1Pt M 𝔫 c₀ τ) U_V),
          PointFn.ofSection d (.of ℂ) (orbitK1Pt M 𝔫 c₀ τ) ≠ 0 →
          letI : IsDomain M.OGlob := M.isDomain_OGlob
          letI : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
          letI : Algebra M.KGlob (OrbitK1LocRing M 𝔫 c₀ U_V τ hτV) :=
            orbitK1LocKGlobAlg M 𝔫 c₀ U_V τ hτV
          ∃ xA : OrbitK1LocRing M 𝔫 c₀ U_V τ hτV ⊗[M.KGlob] OrbitEcyc M 𝔫,
            orbitK1LocTensorIncl M 𝔫 c₀ U_V hU_V τ hτV xA =
              orbitTwistedValHom M 𝔫 c₀ (yOrbSecToL M 𝔫 c₀ U_Z b) ∧
            f (fun w ↦ (τ w : ℂ)) = orbitK1LocTensorEval M 𝔫 c₀ U_V τ hτV xA := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
  let : AlgebraicGeometry.IsIntegral (orbitK1μ M 𝔫 c₀) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let : Algebra M.KGlob (orbitK1μ M 𝔫 c₀).functionField := kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫)
  let : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
  let : Algebra M.KGlob ℂ := (orbitKGlobToComplex M).toAlgebra
  have : IsDominant (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left :=
    isDominant_orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)
  have : IsIntegralHom (yOrbToBaseμ M 𝔫 c₀) := isIntegralHom_yOrbToBaseOfField M 𝔫 c₀ _
  let Ω := orbitK1HalfSpaceDomain M 𝔫 c₀ U_V
  have hΩ_open : IsOpen Ω := isOpen_orbitK1HalfSpaceDomain M 𝔫 c₀ U_V
  obtain ⟨d, hd, n, c, e, hclear⟩ := exists_clearDenom_orbitCompositum M 𝔫 c₀ U_V hU_V
    (orbitTwistedValHom M 𝔫 c₀ (yOrbSecToL M 𝔫 c₀ U_Z b))
  let H : (InfinitePlace F → ℂ) → ℂ := fun z ↦
    PointFn.ofSection d (.of ℂ) (orbitK1Pt M 𝔫 c₀ (fun w ↦ UpperHalfPlane.ofComplex (z w)))
  let G : (InfinitePlace F → ℂ) → ℂ := fun z ↦
    ∑ i : Fin n, PointFn.ofSection (c i) (.of ℂ)
      (orbitK1Pt M 𝔫 c₀ (fun w ↦ UpperHalfPlane.ofComplex (z w))) * orbitEcycToComplex M 𝔫 (e i)
  have hsec_diff : ∀ s : Γ(orbitK1μ M 𝔫 c₀, U_V),
      DifferentiableOn ℂ (fun z ↦ PointFn.ofSection s (.of ℂ)
        (orbitK1Pt M 𝔫 c₀ (fun w ↦ UpperHalfPlane.ofComplex (z w)))) Ω := fun s z hz ↦
    ((holomorphicAt_orbitK1Closure_point M 𝔫 c₀ (muLine P 𝔫) hz.1
      (isRegularOn_ofSection s) hz.2).2).differentiableAt.differentiableWithinAt
  have hH_diff : DifferentiableOn ℂ H Ω := hsec_diff d
  have hG_diff : DifferentiableOn ℂ G Ω := fun z hz ↦ by
    change DifferentiableWithinAt ℂ (fun y ↦ ∑ i : Fin n, _) Ω z
    exact DifferentiableWithinAt.fun_sum fun i _ ↦
      (hsec_diff (c i) z hz).mul (differentiableWithinAt_const _)
  have hH_dense : ∀ z₀ ∈ Ω, ∀ ε > 0, ∃ z ∈ Metric.ball z₀ ε ∩ Ω, H z ≠ 0 := fun z₀ hz₀ ε hε ↦
    orbitK1_section_dense_ne_zero M 𝔫 c₀ U_V hU_V hd hz₀ hε
  obtain ⟨Pb, hPb_mon, hPb_ev⟩ := (yOrbToBaseμ M 𝔫 c₀).isIntegral_app U_Z hU_Z b
  let pV := (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left
  have hPb_bound : ∀ z ∈ Ω, H z ≠ 0 →
      ‖G z / H z‖ ≤ 1 + ∑ i ∈ Finset.range Pb.natDegree,
        ‖PointFn.ofSection (pV.appLE U_Z U_V hUV (Pb.coeff i)) (.of ℂ)
          (orbitK1Pt M 𝔫 c₀ (fun w ↦ UpperHalfPlane.ofComplex (z w)))‖ := fun z hz hHz ↦ by
    let τ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
    have hτV : LandsIn (orbitK1Pt M 𝔫 c₀ τ) U_V := hz.2
    let : Algebra M.KGlob (OrbitK1LocRing M 𝔫 c₀ U_V τ hτV) := orbitK1LocKGlobAlg M 𝔫 c₀ U_V τ hτV
    obtain ⟨xA, hxA_inc, hxA_ev⟩ := hclear τ hτV hHz
    let jZ : Γ(orbitBaseScheme M 𝔫 c₀, U_Z) →+*
        OrbitK1LocRing M 𝔫 c₀ U_V τ hτV ⊗[M.KGlob] OrbitEcyc M 𝔫 :=
      ((Algebra.TensorProduct.includeLeft (R := M.KGlob) (S := M.KGlob)
          (A := OrbitK1LocRing M 𝔫 c₀ U_V τ hτV) (B := OrbitEcyc M 𝔫)).toRingHom.comp
        (algebraMap Γ(orbitK1μ M 𝔫 c₀, U_V) (OrbitK1LocRing M 𝔫 c₀ U_V τ hτV))).comp
        (pV.appLE U_Z U_V hUV).hom
    have hjZ_inc : ∀ a : Γ(orbitBaseScheme M 𝔫 c₀, U_Z),
        orbitK1LocTensorIncl M 𝔫 c₀ U_V hU_V τ hτV (jZ a) =
          orbitTwistedValHom M 𝔫 c₀ (yOrbSecToL M 𝔫 c₀ U_Z ((yOrbToBaseμ M 𝔫 c₀).app U_Z a)) := fun a ↦ by
      rw [yOrbSecToL_app M 𝔫 c₀ U_Z a]
      change orbitK1LocTensorIncl M 𝔫 c₀ U_V hU_V τ hτV (algebraMap _ _ (pV.appLE U_Z U_V hUV a) ⊗ₜ 1) =
        (dominantFunctionFieldMap pV ((orbitBaseScheme M 𝔫 c₀).germToFunctionField U_Z a)) ⊗ₜ 1
      rw [orbitK1LocTensorIncl, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        orbitK1LocToFuncField_algebraMap]
      congr 1
      have hηV : genericPoint (orbitK1μ M 𝔫 c₀) ∈ U_V :=
        TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem U_V
      have : Nonempty (pV ⁻¹ᵁ U_Z : (orbitK1μ M 𝔫 c₀).Opens) := ⟨⟨_, hUV hηV⟩⟩
      have hg := ConcreteCategory.congr_hom (germToFunctionField_comp_dominantFunctionFieldMap pV U_Z) a
      have hres : (pV.appLE U_Z U_V hUV ≫ (orbitK1μ M 𝔫 c₀).germToFunctionField U_V) a =
          (pV.app U_Z ≫ (orbitK1μ M 𝔫 c₀).germToFunctionField (pV ⁻¹ᵁ U_Z)) a := by
        dsimp only [Scheme.Hom.appLE]
        rw [Category.assoc, Scheme.germToFunctionField, Scheme.germToFunctionField,
          (orbitK1μ M 𝔫 c₀).presheaf.germ_res]
      exact hres.trans hg.symm
    have hevA : Pb.eval₂ jZ xA = 0 := by
      apply orbitK1LocTensorIncl_injective M 𝔫 c₀ U_V hU_V τ hτV
      rw [map_zero]
      change (orbitK1LocTensorIncl M 𝔫 c₀ U_V hU_V τ hτV).toRingHom (Pb.eval₂ jZ xA) = 0
      rw [Polynomial.hom_eval₂]
      change Pb.eval₂ ((orbitK1LocTensorIncl M 𝔫 c₀ U_V hU_V τ hτV).toRingHom.comp jZ)
        (orbitK1LocTensorIncl M 𝔫 c₀ U_V hU_V τ hτV xA) = 0
      rw [hxA_inc]
      have hmap : (orbitK1LocTensorIncl M 𝔫 c₀ U_V hU_V τ hτV).toRingHom.comp jZ =
          (orbitTwistedValHom M 𝔫 c₀).comp ((yOrbSecToL M 𝔫 c₀ U_Z).comp
            ((yOrbToBaseμ M 𝔫 c₀).app U_Z).hom) := by
        ext a; exact hjZ_inc a
      rw [hmap, ← Polynomial.hom_eval₂, ← Polynomial.hom_eval₂]
      change orbitTwistedValHom M 𝔫 c₀ (yOrbSecToL M 𝔫 c₀ U_Z (Pb.eval₂ ((yOrbToBaseμ M 𝔫 c₀).app U_Z).hom b)) = 0
      rw [hPb_ev, map_zero, map_zero]
    let evZ : Γ(orbitBaseScheme M 𝔫 c₀, U_Z) →+* ℂ :=
      (orbitK1LocTensorEval M 𝔫 c₀ U_V τ hτV).toRingHom.comp jZ
    have hevZ_eq : ∀ a : Γ(orbitBaseScheme M 𝔫 c₀, U_Z),
        evZ a = PointFn.ofSection (pV.appLE U_Z U_V hUV a) (.of ℂ) (orbitK1Pt M 𝔫 c₀ τ) := fun a ↦ by
      change orbitK1LocTensorEval M 𝔫 c₀ U_V τ hτV (algebraMap _ _ (pV.appLE U_Z U_V hUV a) ⊗ₜ 1) = _
      rw [orbitK1LocTensorEval, Algebra.TensorProduct.lift_tmul, orbitK1LocEval_algebraMap,
        map_one, mul_one]
    have hroot : (Pb.map evZ).eval (G z / H z) = 0 := by
      rw [← hxA_ev, Polynomial.eval_map]
      change Pb.eval₂ ((orbitK1LocTensorEval M 𝔫 c₀ U_V τ hτV).toRingHom.comp jZ)
        ((orbitK1LocTensorEval M 𝔫 c₀ U_V τ hτV).toRingHom xA) = 0
      rw [← Polynomial.hom_eval₂, hevA, map_zero]
    have hmon : (Pb.map evZ).Monic := hPb_mon.map evZ
    have hdeg : (Pb.map evZ).natDegree = Pb.natDegree := hPb_mon.natDegree_map evZ
    refine cauchy_root_bound hmon hroot (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun i hi ↦ ?_
    rw [hdeg] at hi
    rw [Polynomial.coeff_map, hevZ_eq]
    exact Finset.single_le_sum (f := fun j ↦
      ‖PointFn.ofSection (pV.appLE U_Z U_V hUV (Pb.coeff j)) (.of ℂ) (orbitK1Pt M 𝔫 c₀ τ)‖)
      (fun j _ ↦ norm_nonneg _) (Finset.mem_range.mpr hi)
  have hbd : ∀ z₀ ∈ Ω, ∃ ε > 0, ∃ B : ℝ, ∀ z ∈ Metric.ball z₀ ε ∩ Ω, H z ≠ 0 → ‖G z / H z‖ ≤ B := by
    intro z₀ hz₀
    obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.mem_nhds_iff.mp (hΩ_open.mem_nhds hz₀)
    let ε : ℝ := r₀ / 2
    have hε : 0 < ε := half_pos hr₀
    have hcb : Metric.closedBall z₀ ε ⊆ Ω := fun z hz ↦
      hr₀_sub (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt (by dsimp only [ε]; linarith)))
    let boundFn : (InfinitePlace F → ℂ) → ℝ := fun z ↦
      1 + ∑ i ∈ Finset.range Pb.natDegree,
        ‖PointFn.ofSection (pV.appLE U_Z U_V hUV (Pb.coeff i)) (.of ℂ)
          (orbitK1Pt M 𝔫 c₀ (fun w ↦ UpperHalfPlane.ofComplex (z w)))‖
    have hcont : ContinuousOn boundFn (Metric.closedBall z₀ ε) := by
      refine continuousOn_const.add ?_
      refine Finset.induction_on (Finset.range Pb.natDegree) continuousOn_const fun i s his ih ↦ ?_
      have hadd := (((hsec_diff (pV.appLE U_Z U_V hUV (Pb.coeff i))).continuousOn.mono hcb).norm).add ih
      exact hadd.congr fun z _ ↦ by simp only [Pi.add_apply, Finset.sum_insert his]
    obtain ⟨B, hB⟩ := ((isCompact_closedBall z₀ ε).image_of_continuousOn hcont).bddAbove
    exact ⟨ε, hε, B, fun z hz hHz ↦
      (hPb_bound z hz.2 hHz).trans (hB ⟨z, Metric.ball_subset_closedBall hz.1, rfl⟩)⟩
  obtain ⟨f, hf_diff, hf_ne, -⟩ :=
    exists_holomorphic_quot_of_locallyBounded hΩ_open hG_diff hH_diff hH_dense hbd
  refine ⟨f, hf_diff, d, hd, fun τ hτV hd_ne ↦ ?_⟩
  let z : InfinitePlace F → ℂ := fun w ↦ (τ w : ℂ)
  have hz_of : (fun w ↦ UpperHalfPlane.ofComplex (z w)) = τ :=
    funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ w).im_pos
  have hzΩ : z ∈ Ω := ⟨fun w ↦ (τ w).im_pos, by rwa [hz_of]⟩
  have hHz : H z ≠ 0 := by simpa only [H, hz_of] using hd_ne
  obtain ⟨xA, hxA_inc, hxA_ev⟩ := hclear τ hτV hd_ne
  refine ⟨xA, hxA_inc, ?_⟩
  rw [hf_ne z hzΩ hHz]
  simpa only [G, H, hz_of] using hxA_ev.symm

end OrbitSecEval

end Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
