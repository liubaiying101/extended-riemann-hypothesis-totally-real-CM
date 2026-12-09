module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.OrbitSecEval
import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.OrbitLocCompat
import Mathlib.Tactic.HaveI

/-!
# Canonical Ring Hom `yOrbSecEvalHom` on Affine Opens of `yOrbμ` (`GlobalEval/OrbitSecEvalRing`)

Glues the local holomorphic extensions from `OrbitSecEval` across affine opens of `orbitK1μ` to
define the canonical ring homomorphism
`yOrbSecEvalHom M 𝔫 c₀ U_Z hU_Z τ hτZ : Γ(yOrbμ, π⁻¹ U_Z) →+* ℂ`, and establishes:
- chart independence (`yOrbSecEval_eq_local`), analyticity (`analyticAt_yOrbSecEvalHom`);
- compatibility with `yOrbToBaseμ.app` (`yOrbSecEvalHom_app`), restriction (`yOrbSecEvalHom_res`),
  evaluation at `orbitTwistedTau` (`yOrbSecEvalHom_at_tau`), `OrbitG0`-action (`yOrbSecEvalHom_act`),
  and `orbitCore`-invariance (`yOrbSecEvalHom_orbitCore`).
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

section OrbitSecEvalRing

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
  (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)

private lemma res_ne_zero_of_ne_zero {U_W U_V : (orbitK1μ M 𝔫 c₀).Opens}
    [Nonempty U_W] [Nonempty U_V] (hU_W : IsAffineOpen U_W) (hU_V : IsAffineOpen U_V)
    (hle : U_W ≤ U_V) {d : Γ(orbitK1μ M 𝔫 c₀, U_V)} (hd : d ≠ 0) :
    (orbitK1μ M 𝔫 c₀).presheaf.map (homOfLE hle).op d ≠ 0 := by
  let : AlgebraicGeometry.IsIntegral (orbitK1μ M 𝔫 c₀) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  have : IsFractionRing Γ(orbitK1μ M 𝔫 c₀, U_V) (orbitK1μ M 𝔫 c₀).functionField :=
    functionField_isFractionRing_of_isAffineOpen _ U_V hU_V
  have : IsFractionRing Γ(orbitK1μ M 𝔫 c₀, U_W) (orbitK1μ M 𝔫 c₀).functionField :=
    functionField_isFractionRing_of_isAffineOpen _ U_W hU_W
  intro h0
  have hgerm : (orbitK1μ M 𝔫 c₀).germToFunctionField U_V d = 0 := by
    rw [← ConcreteCategory.congr_hom ((orbitK1μ M 𝔫 c₀).presheaf.germ_res (homOfLE hle)
      (genericPoint _) (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem U_W)) d]
    change (orbitK1μ M 𝔫 c₀).germToFunctionField U_W
      ((orbitK1μ M 𝔫 c₀).presheaf.map (homOfLE hle).op d) = 0
    rw [h0, map_zero]
  exact hd (IsFractionRing.injective Γ(orbitK1μ M 𝔫 c₀, U_V) (orbitK1μ M 𝔫 c₀).functionField
    (hgerm.trans (map_zero _).symm))

/-- Two local holomorphic extensions for sections with the same image in `OrbitTwistedField` agree
on the overlap of their affine charts. -/
theorem yOrbSecEvalLocal_eq
    {U_Z₁ U_Z₂ : (orbitBaseScheme M 𝔫 c₀).Opens} [Nonempty U_Z₁] [Nonempty U_Z₂]
    {U_V₁ U_V₂ : (orbitK1μ M 𝔫 c₀).Opens} [Nonempty U_V₁] [Nonempty U_V₂]
    (hU_V₁ : IsAffineOpen U_V₁) (hU_V₂ : IsAffineOpen U_V₂)
    {b₁ : Γ(yOrbμ M 𝔫 c₀, yOrbToBaseμ M 𝔫 c₀ ⁻¹ᵁ U_Z₁)}
    {b₂ : Γ(yOrbμ M 𝔫 c₀, yOrbToBaseμ M 𝔫 c₀ ⁻¹ᵁ U_Z₂)}
    (hb : yOrbSecToL M 𝔫 c₀ U_Z₁ b₁ = yOrbSecToL M 𝔫 c₀ U_Z₂ b₂)
    {f₁ f₂ : (InfinitePlace F → ℂ) → ℂ}
    (hf₁_diff : DifferentiableOn ℂ f₁ (orbitK1HalfSpaceDomain M 𝔫 c₀ U_V₁))
    (hf₂_diff : DifferentiableOn ℂ f₂ (orbitK1HalfSpaceDomain M 𝔫 c₀ U_V₂))
    {d₁ : Γ(orbitK1μ M 𝔫 c₀, U_V₁)} (hd₁ : d₁ ≠ 0)
    {d₂ : Γ(orbitK1μ M 𝔫 c₀, U_V₂)} (hd₂ : d₂ ≠ 0)
    (hf₁_spec : ∀ (τ : HilbertHalfSpace F) (hτV : LandsIn (orbitK1Pt M 𝔫 c₀ τ) U_V₁),
      PointFn.ofSection d₁ (.of ℂ) (orbitK1Pt M 𝔫 c₀ τ) ≠ 0 →
      letI : IsDomain M.OGlob := M.isDomain_OGlob
      letI : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
      letI : Algebra M.KGlob (OrbitK1LocRing M 𝔫 c₀ U_V₁ τ hτV) :=
        orbitK1LocKGlobAlg M 𝔫 c₀ U_V₁ τ hτV
      ∃ xA, orbitK1LocTensorIncl M 𝔫 c₀ U_V₁ hU_V₁ τ hτV xA =
          orbitTwistedValHom M 𝔫 c₀ (yOrbSecToL M 𝔫 c₀ U_Z₁ b₁) ∧
        f₁ (fun w ↦ (τ w : ℂ)) = orbitK1LocTensorEval M 𝔫 c₀ U_V₁ τ hτV xA)
    (hf₂_spec : ∀ (τ : HilbertHalfSpace F) (hτV : LandsIn (orbitK1Pt M 𝔫 c₀ τ) U_V₂),
      PointFn.ofSection d₂ (.of ℂ) (orbitK1Pt M 𝔫 c₀ τ) ≠ 0 →
      letI : IsDomain M.OGlob := M.isDomain_OGlob
      letI : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
      letI : Algebra M.KGlob (OrbitK1LocRing M 𝔫 c₀ U_V₂ τ hτV) :=
        orbitK1LocKGlobAlg M 𝔫 c₀ U_V₂ τ hτV
      ∃ xA, orbitK1LocTensorIncl M 𝔫 c₀ U_V₂ hU_V₂ τ hτV xA =
          orbitTwistedValHom M 𝔫 c₀ (yOrbSecToL M 𝔫 c₀ U_Z₂ b₂) ∧
        f₂ (fun w ↦ (τ w : ℂ)) = orbitK1LocTensorEval M 𝔫 c₀ U_V₂ τ hτV xA)
    {τ : HilbertHalfSpace F} (hτ₁ : LandsIn (orbitK1Pt M 𝔫 c₀ τ) U_V₁)
    (hτ₂ : LandsIn (orbitK1Pt M 𝔫 c₀ τ) U_V₂) :
    f₁ (fun w ↦ (τ w : ℂ)) = f₂ (fun w ↦ (τ w : ℂ)) := by
  let : AlgebraicGeometry.IsIntegral (orbitK1μ M 𝔫 c₀) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  obtain ⟨U_W, hU_W, hτW_mem, hUW_le⟩ := exists_isAffineOpen_mem_and_subset
    (U := U_V₁ ⊓ U_V₂) ⟨landsIn_iff_mem.mp hτ₁, landsIn_iff_mem.mp hτ₂⟩
  have hle₁ : U_W ≤ U_V₁ := hUW_le.trans inf_le_left
  have hle₂ : U_W ≤ U_V₂ := hUW_le.trans inf_le_right
  have : Nonempty U_W := ⟨⟨_, hτW_mem⟩⟩
  have hτW : LandsIn (orbitK1Pt M 𝔫 c₀ τ) U_W := landsIn_iff_mem.mpr hτW_mem
  obtain ⟨dW, hdW, _, _, _, hclearW⟩ := exists_clearDenom_orbitCompositum M 𝔫 c₀ U_W hU_W
    (orbitTwistedValHom M 𝔫 c₀ (yOrbSecToL M 𝔫 c₀ U_Z₁ b₁))
  let d₁' := (orbitK1μ M 𝔫 c₀).presheaf.map (homOfLE hle₁).op d₁
  let d₂' := (orbitK1μ M 𝔫 c₀).presheaf.map (homOfLE hle₂).op d₂
  have hd_ne : d₁' * d₂' * dW ≠ 0 :=
    mul_ne_zero (mul_ne_zero (res_ne_zero_of_ne_zero M 𝔫 c₀ hU_W hU_V₁ hle₁ hd₁)
      (res_ne_zero_of_ne_zero M 𝔫 c₀ hU_W hU_V₂ hle₂ hd₂)) hdW
  have hΩ_sub₁ : orbitK1HalfSpaceDomain M 𝔫 c₀ U_W ⊆ orbitK1HalfSpaceDomain M 𝔫 c₀ U_V₁ :=
    fun _ hz ↦ ⟨hz.1, hz.2.mono hle₁⟩
  have hΩ_sub₂ : orbitK1HalfSpaceDomain M 𝔫 c₀ U_W ⊆ orbitK1HalfSpaceDomain M 𝔫 c₀ U_V₂ :=
    fun _ hz ↦ ⟨hz.1, hz.2.mono hle₂⟩
  let z₀ : InfinitePlace F → ℂ := fun w ↦ (τ w : ℂ)
  have hz₀_of : (fun w ↦ UpperHalfPlane.ofComplex (z₀ w)) = τ :=
    funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ w).im_pos
  have hz₀W : z₀ ∈ orbitK1HalfSpaceDomain M 𝔫 c₀ U_W := ⟨fun w ↦ (τ w).im_pos, by rwa [hz₀_of]⟩
  exact eqOn_of_eqOn_section_ne_zero M 𝔫 c₀ U_W hU_W hd_ne
    (isOpen_orbitK1HalfSpaceDomain M 𝔫 c₀ U_W) Set.Subset.rfl
    (hf₁_diff.continuousOn.mono hΩ_sub₁) (hf₂_diff.continuousOn.mono hΩ_sub₂) (fun z hz hdz ↦ by
      let τ' : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
      have hτ'W : LandsIn (orbitK1Pt M 𝔫 c₀ τ') U_W := hz.2
      have hmul : PointFn.ofSection (d₁' * d₂' * dW) (.of ℂ) (orbitK1Pt M 𝔫 c₀ τ') =
          PointFn.ofSection d₁ (.of ℂ) (orbitK1Pt M 𝔫 c₀ τ') *
          PointFn.ofSection d₂ (.of ℂ) (orbitK1Pt M 𝔫 c₀ τ') *
          PointFn.ofSection dW (.of ℂ) (orbitK1Pt M 𝔫 c₀ τ') := by
        rw [ofSection_eq hτ'W, map_mul, map_mul, ← ofSection_eq hτ'W, ← ofSection_eq hτ'W,
          ← ofSection_eq hτ'W, ofSection_map (s := d₁) (homOfLE hle₁).op hτ'W,
          ofSection_map (s := d₂) (homOfLE hle₂).op hτ'W]
      rw [hmul] at hdz
      have hd1' : PointFn.ofSection d₁ (.of ℂ) (orbitK1Pt M 𝔫 c₀ τ') ≠ 0 :=
        left_ne_zero_of_mul (left_ne_zero_of_mul hdz)
      have hd2' : PointFn.ofSection d₂ (.of ℂ) (orbitK1Pt M 𝔫 c₀ τ') ≠ 0 :=
        right_ne_zero_of_mul (left_ne_zero_of_mul hdz)
      have hdW' : PointFn.ofSection dW (.of ℂ) (orbitK1Pt M 𝔫 c₀ τ') ≠ 0 :=
        right_ne_zero_of_mul hdz
      obtain ⟨xA₁, hx₁_inc, hx₁_ev⟩ := hf₁_spec τ' (hτ'W.mono hle₁) hd1'
      obtain ⟨xA₂, hx₂_inc, hx₂_ev⟩ := hf₂_spec τ' (hτ'W.mono hle₂) hd2'
      obtain ⟨xAW, hxW_inc, -⟩ := hclearW τ' hτ'W hdW'
      have hz_eq : (fun w ↦ (τ' w : ℂ)) = z :=
        funext fun w ↦ congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (hz.1 w))
      rw [hz_eq] at hx₁_ev hx₂_ev
      rw [hx₁_ev, hx₂_ev,
        orbitK1LocTensorEval_eq_of_le M 𝔫 c₀ hU_W hU_V₁ hle₁ hτ'W xA₁ xAW (hx₁_inc.trans hxW_inc.symm),
        orbitK1LocTensorEval_eq_of_le M 𝔫 c₀ hU_W hU_V₂ hle₂ hτ'W xA₂ xAW
          (hx₂_inc.trans (by rw [← hb, hxW_inc]))]) hz₀W

lemma landsIn_orbitK1ToBase_preimage (U_Z : (orbitBaseScheme M 𝔫 c₀).Opens)
    {τ : HilbertHalfSpace F} (hτZ : LandsIn (orbitBasePt M 𝔫 c₀ τ) U_Z) :
    LandsIn (orbitK1Pt M 𝔫 c₀ τ) ((orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left ⁻¹ᵁ U_Z) := by
  refine landsIn_iff_mem.mpr ?_
  change (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left (orbitK1Pt M 𝔫 c₀ τ specCPt) ∈ U_Z
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, orbitK1ToBase_point]
  exact landsIn_iff_mem.mp hτZ

/-- Canonical complex evaluation of `b ∈ Γ(yOrbμ, π⁻¹ U_Z)` at any `τ` with `ptZ τ ∈ U_Z`. -/
def yOrbSecEval (U_Z : (orbitBaseScheme M 𝔫 c₀).Opens) [Nonempty U_Z] (hU_Z : IsAffineOpen U_Z)
    (b : Γ(yOrbμ M 𝔫 c₀, yOrbToBaseμ M 𝔫 c₀ ⁻¹ᵁ U_Z))
    (τ : HilbertHalfSpace F) (hτZ : LandsIn (orbitBasePt M 𝔫 c₀ τ) U_Z) : ℂ :=
  have hex := exists_isAffineOpen_mem_and_subset
    (U := (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left ⁻¹ᵁ U_Z)
    (landsIn_iff_mem.mp (landsIn_orbitK1ToBase_preimage M 𝔫 c₀ U_Z hτZ))
  haveI : Nonempty hex.choose := ⟨⟨_, hex.choose_spec.2.1⟩⟩
  (exists_yOrbSecEval_local M 𝔫 c₀ U_Z hU_Z hex.choose hex.choose_spec.1
    hex.choose_spec.2.2 b).choose (fun w ↦ (τ w : ℂ))

/-- `yOrbSecEval` agrees with ANY local holomorphic extension on an affine chart `U_V` containing `ptV τ`. -/
theorem yOrbSecEval_eq_local (U_Z : (orbitBaseScheme M 𝔫 c₀).Opens) [Nonempty U_Z]
    (hU_Z : IsAffineOpen U_Z) (U_V : (orbitK1μ M 𝔫 c₀).Opens) [Nonempty U_V]
    (hU_V : IsAffineOpen U_V) (hUV : U_V ≤ (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left ⁻¹ᵁ U_Z)
    (b : Γ(yOrbμ M 𝔫 c₀, yOrbToBaseμ M 𝔫 c₀ ⁻¹ᵁ U_Z))
    {τ : HilbertHalfSpace F} (hτV : LandsIn (orbitK1Pt M 𝔫 c₀ τ) U_V)
    (hτZ : LandsIn (orbitBasePt M 𝔫 c₀ τ) U_Z) :
    yOrbSecEval M 𝔫 c₀ U_Z hU_Z b τ hτZ =
      (exists_yOrbSecEval_local M 𝔫 c₀ U_Z hU_Z U_V hU_V hUV b).choose (fun w ↦ (τ w : ℂ)) := by
  dsimp only [yOrbSecEval]
  set hex := exists_isAffineOpen_mem_and_subset
    (U := (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left ⁻¹ᵁ U_Z)
    (landsIn_iff_mem.mp (landsIn_orbitK1ToBase_preimage M 𝔫 c₀ U_Z hτZ))
  have : Nonempty hex.choose := ⟨⟨_, hex.choose_spec.2.1⟩⟩
  have h1 := (exists_yOrbSecEval_local M 𝔫 c₀ U_Z hU_Z hex.choose hex.choose_spec.1
    hex.choose_spec.2.2 b).choose_spec
  have h2 := (exists_yOrbSecEval_local M 𝔫 c₀ U_Z hU_Z U_V hU_V hUV b).choose_spec
  exact yOrbSecEvalLocal_eq M 𝔫 c₀ hex.choose_spec.1 hU_V rfl h1.1 h2.1
    h1.2.choose_spec.1 h2.2.choose_spec.1 h1.2.choose_spec.2 h2.2.choose_spec.2
    (landsIn_iff_mem.mpr hex.choose_spec.2.1) hτV

/-- `yOrbSecEval` as a ring homomorphism `Γ(yOrbμ, π⁻¹ U_Z) →+* ℂ`. -/
def yOrbSecEvalHom (U_Z : (orbitBaseScheme M 𝔫 c₀).Opens) [Nonempty U_Z] (hU_Z : IsAffineOpen U_Z)
    (τ : HilbertHalfSpace F) (hτZ : LandsIn (orbitBasePt M 𝔫 c₀ τ) U_Z) :
    Γ(yOrbμ M 𝔫 c₀, yOrbToBaseμ M 𝔫 c₀ ⁻¹ᵁ U_Z) →+* ℂ where
  toFun b := yOrbSecEval M 𝔫 c₀ U_Z hU_Z b τ hτZ
  map_one' := by
    let : AlgebraicGeometry.IsIntegral (orbitK1μ M 𝔫 c₀) :=
      isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
    obtain ⟨U_V, hU_V, hτV_mem, hUV⟩ := exists_isAffineOpen_mem_and_subset
      (U := (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left ⁻¹ᵁ U_Z)
      (landsIn_iff_mem.mp (landsIn_orbitK1ToBase_preimage M 𝔫 c₀ U_Z hτZ))
    have : Nonempty U_V := ⟨⟨_, hτV_mem⟩⟩
    have hτV : LandsIn (orbitK1Pt M 𝔫 c₀ τ) U_V := landsIn_iff_mem.mpr hτV_mem
    rw [yOrbSecEval_eq_local M 𝔫 c₀ U_Z hU_Z U_V hU_V hUV 1 hτV hτZ]
    set ex := exists_yOrbSecEval_local M 𝔫 c₀ U_Z hU_Z U_V hU_V hUV 1
    let z₀ : InfinitePlace F → ℂ := fun w ↦ (τ w : ℂ)
    have hz₀_of : (fun w ↦ UpperHalfPlane.ofComplex (z₀ w)) = τ :=
      funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ w).im_pos
    exact eqOn_of_eqOn_section_ne_zero M 𝔫 c₀ U_V hU_V ex.choose_spec.2.choose_spec.1
      (isOpen_orbitK1HalfSpaceDomain M 𝔫 c₀ U_V) Set.Subset.rfl ex.choose_spec.1.continuousOn
      continuousOn_const (fun z hz hdz ↦ by
        let τ' : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
        obtain ⟨xA, hxA_inc, hxA_ev⟩ := ex.choose_spec.2.choose_spec.2 τ' hz.2 hdz
        have hz_eq : (fun w ↦ (τ' w : ℂ)) = z :=
          funext fun w ↦ congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (hz.1 w))
        rw [hz_eq] at hxA_ev
        have hx1 : xA = 1 := orbitK1LocTensorIncl_injective M 𝔫 c₀ U_V hU_V τ' hz.2
          (by rw [hxA_inc, map_one, map_one, map_one])
        rw [hxA_ev, hx1, map_one]) ⟨fun w ↦ (τ w).im_pos, by rwa [hz₀_of]⟩
  map_zero' := by
    let : AlgebraicGeometry.IsIntegral (orbitK1μ M 𝔫 c₀) :=
      isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
    obtain ⟨U_V, hU_V, hτV_mem, hUV⟩ := exists_isAffineOpen_mem_and_subset
      (U := (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left ⁻¹ᵁ U_Z)
      (landsIn_iff_mem.mp (landsIn_orbitK1ToBase_preimage M 𝔫 c₀ U_Z hτZ))
    have : Nonempty U_V := ⟨⟨_, hτV_mem⟩⟩
    have hτV : LandsIn (orbitK1Pt M 𝔫 c₀ τ) U_V := landsIn_iff_mem.mpr hτV_mem
    rw [yOrbSecEval_eq_local M 𝔫 c₀ U_Z hU_Z U_V hU_V hUV 0 hτV hτZ]
    set ex := exists_yOrbSecEval_local M 𝔫 c₀ U_Z hU_Z U_V hU_V hUV 0
    let z₀ : InfinitePlace F → ℂ := fun w ↦ (τ w : ℂ)
    have hz₀_of : (fun w ↦ UpperHalfPlane.ofComplex (z₀ w)) = τ :=
      funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ w).im_pos
    exact eqOn_of_eqOn_section_ne_zero M 𝔫 c₀ U_V hU_V ex.choose_spec.2.choose_spec.1
      (isOpen_orbitK1HalfSpaceDomain M 𝔫 c₀ U_V) Set.Subset.rfl ex.choose_spec.1.continuousOn
      continuousOn_const (fun z hz hdz ↦ by
        let τ' : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
        obtain ⟨xA, hxA_inc, hxA_ev⟩ := ex.choose_spec.2.choose_spec.2 τ' hz.2 hdz
        have hz_eq : (fun w ↦ (τ' w : ℂ)) = z :=
          funext fun w ↦ congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (hz.1 w))
        rw [hz_eq] at hxA_ev
        have hx0 : xA = 0 := orbitK1LocTensorIncl_injective M 𝔫 c₀ U_V hU_V τ' hz.2
          (by rw [hxA_inc, map_zero, map_zero, map_zero])
        rw [hxA_ev, hx0, map_zero]) ⟨fun w ↦ (τ w).im_pos, by rwa [hz₀_of]⟩
  map_add' b₁ b₂ := by
    let : AlgebraicGeometry.IsIntegral (orbitK1μ M 𝔫 c₀) :=
      isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
    obtain ⟨U_V, hU_V, hτV_mem, hUV⟩ := exists_isAffineOpen_mem_and_subset
      (U := (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left ⁻¹ᵁ U_Z)
      (landsIn_iff_mem.mp (landsIn_orbitK1ToBase_preimage M 𝔫 c₀ U_Z hτZ))
    have : Nonempty U_V := ⟨⟨_, hτV_mem⟩⟩
    have hτV : LandsIn (orbitK1Pt M 𝔫 c₀ τ) U_V := landsIn_iff_mem.mpr hτV_mem
    rw [yOrbSecEval_eq_local M 𝔫 c₀ U_Z hU_Z U_V hU_V hUV (b₁ + b₂) hτV hτZ,
      yOrbSecEval_eq_local M 𝔫 c₀ U_Z hU_Z U_V hU_V hUV b₁ hτV hτZ,
      yOrbSecEval_eq_local M 𝔫 c₀ U_Z hU_Z U_V hU_V hUV b₂ hτV hτZ]
    set ex₁ := exists_yOrbSecEval_local M 𝔫 c₀ U_Z hU_Z U_V hU_V hUV b₁
    set ex₂ := exists_yOrbSecEval_local M 𝔫 c₀ U_Z hU_Z U_V hU_V hUV b₂
    set ex₃ := exists_yOrbSecEval_local M 𝔫 c₀ U_Z hU_Z U_V hU_V hUV (b₁ + b₂)
    have hd_ne : ex₁.choose_spec.2.choose * ex₂.choose_spec.2.choose * ex₃.choose_spec.2.choose ≠ 0 :=
      mul_ne_zero (mul_ne_zero ex₁.choose_spec.2.choose_spec.1 ex₂.choose_spec.2.choose_spec.1)
        ex₃.choose_spec.2.choose_spec.1
    let z₀ : InfinitePlace F → ℂ := fun w ↦ (τ w : ℂ)
    have hz₀_of : (fun w ↦ UpperHalfPlane.ofComplex (z₀ w)) = τ :=
      funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ w).im_pos
    exact eqOn_of_eqOn_section_ne_zero M 𝔫 c₀ U_V hU_V hd_ne
      (isOpen_orbitK1HalfSpaceDomain M 𝔫 c₀ U_V) Set.Subset.rfl ex₃.choose_spec.1.continuousOn
      (ex₁.choose_spec.1.continuousOn.add ex₂.choose_spec.1.continuousOn) (fun z hz hdz ↦ by
        let τ' : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
        have hmul : PointFn.ofSection (ex₁.choose_spec.2.choose * ex₂.choose_spec.2.choose *
            ex₃.choose_spec.2.choose) (.of ℂ) (orbitK1Pt M 𝔫 c₀ τ') =
            PointFn.ofSection ex₁.choose_spec.2.choose (.of ℂ) (orbitK1Pt M 𝔫 c₀ τ') *
            PointFn.ofSection ex₂.choose_spec.2.choose (.of ℂ) (orbitK1Pt M 𝔫 c₀ τ') *
            PointFn.ofSection ex₃.choose_spec.2.choose (.of ℂ) (orbitK1Pt M 𝔫 c₀ τ') := by
          rw [ofSection_eq hz.2, map_mul, map_mul, ← ofSection_eq hz.2, ← ofSection_eq hz.2,
            ← ofSection_eq hz.2]
        rw [hmul] at hdz
        obtain ⟨x₁, h1i, h1e⟩ := ex₁.choose_spec.2.choose_spec.2 τ' hz.2
          (left_ne_zero_of_mul (left_ne_zero_of_mul hdz))
        obtain ⟨x₂, h2i, h2e⟩ := ex₂.choose_spec.2.choose_spec.2 τ' hz.2
          (right_ne_zero_of_mul (left_ne_zero_of_mul hdz))
        obtain ⟨x₃, h3i, h3e⟩ := ex₃.choose_spec.2.choose_spec.2 τ' hz.2 (right_ne_zero_of_mul hdz)
        have hz_eq : (fun w ↦ (τ' w : ℂ)) = z :=
          funext fun w ↦ congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (hz.1 w))
        rw [hz_eq] at h1e h2e h3e
        have hx3 : x₃ = x₁ + x₂ := orbitK1LocTensorIncl_injective M 𝔫 c₀ U_V hU_V τ' hz.2
          (by rw [map_add, h1i, h2i, h3i, map_add, map_add])
        rw [h3e, hx3, map_add, ← h1e, ← h2e]; rfl) ⟨fun w ↦ (τ w).im_pos, by rwa [hz₀_of]⟩
  map_mul' b₁ b₂ := by
    let : AlgebraicGeometry.IsIntegral (orbitK1μ M 𝔫 c₀) :=
      isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
    obtain ⟨U_V, hU_V, hτV_mem, hUV⟩ := exists_isAffineOpen_mem_and_subset
      (U := (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left ⁻¹ᵁ U_Z)
      (landsIn_iff_mem.mp (landsIn_orbitK1ToBase_preimage M 𝔫 c₀ U_Z hτZ))
    have : Nonempty U_V := ⟨⟨_, hτV_mem⟩⟩
    have hτV : LandsIn (orbitK1Pt M 𝔫 c₀ τ) U_V := landsIn_iff_mem.mpr hτV_mem
    rw [yOrbSecEval_eq_local M 𝔫 c₀ U_Z hU_Z U_V hU_V hUV (b₁ * b₂) hτV hτZ,
      yOrbSecEval_eq_local M 𝔫 c₀ U_Z hU_Z U_V hU_V hUV b₁ hτV hτZ,
      yOrbSecEval_eq_local M 𝔫 c₀ U_Z hU_Z U_V hU_V hUV b₂ hτV hτZ]
    set ex₁ := exists_yOrbSecEval_local M 𝔫 c₀ U_Z hU_Z U_V hU_V hUV b₁
    set ex₂ := exists_yOrbSecEval_local M 𝔫 c₀ U_Z hU_Z U_V hU_V hUV b₂
    set ex₃ := exists_yOrbSecEval_local M 𝔫 c₀ U_Z hU_Z U_V hU_V hUV (b₁ * b₂)
    have hd_ne : ex₁.choose_spec.2.choose * ex₂.choose_spec.2.choose * ex₃.choose_spec.2.choose ≠ 0 :=
      mul_ne_zero (mul_ne_zero ex₁.choose_spec.2.choose_spec.1 ex₂.choose_spec.2.choose_spec.1)
        ex₃.choose_spec.2.choose_spec.1
    let z₀ : InfinitePlace F → ℂ := fun w ↦ (τ w : ℂ)
    have hz₀_of : (fun w ↦ UpperHalfPlane.ofComplex (z₀ w)) = τ :=
      funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ w).im_pos
    exact eqOn_of_eqOn_section_ne_zero M 𝔫 c₀ U_V hU_V hd_ne
      (isOpen_orbitK1HalfSpaceDomain M 𝔫 c₀ U_V) Set.Subset.rfl ex₃.choose_spec.1.continuousOn
      (ex₁.choose_spec.1.continuousOn.mul ex₂.choose_spec.1.continuousOn) (fun z hz hdz ↦ by
        let τ' : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
        have hmul : PointFn.ofSection (ex₁.choose_spec.2.choose * ex₂.choose_spec.2.choose *
            ex₃.choose_spec.2.choose) (.of ℂ) (orbitK1Pt M 𝔫 c₀ τ') =
            PointFn.ofSection ex₁.choose_spec.2.choose (.of ℂ) (orbitK1Pt M 𝔫 c₀ τ') *
            PointFn.ofSection ex₂.choose_spec.2.choose (.of ℂ) (orbitK1Pt M 𝔫 c₀ τ') *
            PointFn.ofSection ex₃.choose_spec.2.choose (.of ℂ) (orbitK1Pt M 𝔫 c₀ τ') := by
          rw [ofSection_eq hz.2, map_mul, map_mul, ← ofSection_eq hz.2, ← ofSection_eq hz.2,
            ← ofSection_eq hz.2]
        rw [hmul] at hdz
        obtain ⟨x₁, h1i, h1e⟩ := ex₁.choose_spec.2.choose_spec.2 τ' hz.2
          (left_ne_zero_of_mul (left_ne_zero_of_mul hdz))
        obtain ⟨x₂, h2i, h2e⟩ := ex₂.choose_spec.2.choose_spec.2 τ' hz.2
          (right_ne_zero_of_mul (left_ne_zero_of_mul hdz))
        obtain ⟨x₃, h3i, h3e⟩ := ex₃.choose_spec.2.choose_spec.2 τ' hz.2 (right_ne_zero_of_mul hdz)
        have hz_eq : (fun w ↦ (τ' w : ℂ)) = z :=
          funext fun w ↦ congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (hz.1 w))
        rw [hz_eq] at h1e h2e h3e
        have hx3 : x₃ = x₁ * x₂ := orbitK1LocTensorIncl_injective M 𝔫 c₀ U_V hU_V τ' hz.2
          (by rw [map_mul, h1i, h2i, h3i, map_mul, map_mul])
        rw [h3e, hx3, map_mul, ← h1e, ← h2e]; rfl) ⟨fun w ↦ (τ w).im_pos, by rwa [hz₀_of]⟩

end OrbitSecEvalRing

end Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
