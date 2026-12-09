module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.BorelQExpAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitAbPairForms
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitFieldFracEmb
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitSegreRatioEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.TorsionSepForms
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Ring

/-!
# Level & `μ_𝔫`-Torsion Theta Ratios in `ℂ[K(U')]` (`OrbitK1RatioEval`)

1. `orbitK1ToFracℂ_germ_eq_div` & `lineBundle_ratio_mem_adjoin_K1`: general criterion placing a
   holomorphic quotient `f₁ / f₂` in `Algebra.adjoin ℂ (Set.range (orbitK1ToFracℂ M 𝔫 c₀))`.
2. `rmLevelAbHol_div_mem_adjoin_K1`, `orbitAbPairForm_div_mem_adjoin_K1`, and
   `torsAbHol_div_mem_adjoin_K1`, plus `rmLevelRatioForm_div_eq_abHol` and
   `torsRatioForm_div_eq_abHol`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsDedekindDomain IsLocalRing Limits
  NumberField NumberField.InfinitePlace Over TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields TauCeti.HilbertModular Topology UpperHalfPlane
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality
  New New.PointFn New.Variety
open scoped Matrix nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

private lemma exists_pt_in_W_and_ne_zero (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    {g : HolomorphicHalfSpaceRing F} (hg : g ≠ 0) :
    ∃ τ₁ : HilbertHalfSpace F, g.1 τ₁ ≠ 0 ∧
      New.LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ₁).left (stdBaseQD M 𝔫 c₀).ch.W_K1 := by
  let qd := stdBaseQD M 𝔫 c₀
  by_contra! hall
  apply hg
  refine holomorphic_eq_zero_of_nhd (τ₀ := qd.ch.τ₀) ?_
  filter_upwards [qd.ch.hW_K1_nhd qd.ch.τ₀ qd.ch.hW_K1_pt] with z hz
  by_contra hne
  exact hall (fun w ↦ UpperHalfPlane.ofComplex (z w)) hne hz

lemma div_eq_div_of_nhd_aux {K : Type*} [Field K] {aN aD sN sD f₁ f₂ : K}
    (haD : aD ≠ 0) (hsN : sN ≠ 0) (hf₂ : f₂ ≠ 0) (h : aN * sD * f₂ = f₁ * (aD * sN)) :
    (aN / aD) / (sN / sD) = f₁ / f₂ := by
  rw [show (aN / aD) / (sN / sD) = (aN * sD) / (aD * sN) by
    simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring]
  exact (div_eq_div_iff (mul_ne_zero haD hsN) hf₂).mpr h

/-- If `r ∈ Γ(U', W)` evaluates to `f₁ / f₂` in a neighborhood of `τ₁` where `point τ₁` lands in
`W ⊓ W_K1`, then `orbitK1ToFracℂ (germ r) = f₁ / f₂`. -/
theorem orbitK1ToFracℂ_germ_eq_div_nhd (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    (W : (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).Opens)
    (r : Γ(orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫), W))
    {f₁ f₂ : HolomorphicHalfSpaceRing F} (hf₂ : f₂ ≠ 0)
    (τ₁ : HilbertHalfSpace F)
    (hτ₁_W : New.LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ₁).left W)
    (hτ₁_W0 : New.LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ₁).left
      (stdBaseQD M 𝔫 c₀).ch.W_K1)
    (hev : ∀ᶠ z : InfinitePlace F → ℂ in 𝓝 (fun w ↦ (τ₁ w : ℂ)),
      let τz := fun w ↦ UpperHalfPlane.ofComplex (z w)
      New.LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τz).left W ∧
      New.PointFn.ofSection r (.of ℂ) ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τz).left *
        f₂.1 τz = f₁.1 τz) :
    letI := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
    ∃ _ : Nonempty W,
      orbitK1ToFracℂ M 𝔫 c₀ ((orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).germToFunctionField W r) =
        algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F)) f₁ /
          algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F)) f₂ := by
  let U' := orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let : AlgebraicGeometry.IsIntegral U' := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let qd := stdBaseQD M 𝔫 c₀
  have hW_ne : Nonempty W := ⟨⟨((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ₁).left (closedPoint ℂ), hτ₁_W trivial⟩⟩
  have : Nonempty qd.ch.W_K1 := ⟨⟨((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ₁).left (closedPoint ℂ), hτ₁_W0 trivial⟩⟩
  let V : U'.Opens := W ⊓ qd.ch.W_K1
  have : Nonempty V := ⟨⟨((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ₁).left (closedPoint ℂ),
    ⟨hτ₁_W trivial, hτ₁_W0 trivial⟩⟩⟩
  refine ⟨hW_ne, ?_⟩
  let : IsDomain Γ(U', qd.ch.W_K1) :=
    Function.Injective.isDomain (orbitK1ChartToFracℂ M 𝔫 c₀) (orbitK1ChartToFracℂ_injective M 𝔫 c₀)
  let : Algebra Γ(U', qd.ch.W_K1) U'.functionField := (U'.germToFunctionField qd.ch.W_K1).hom.toAlgebra
  have : IsFractionRing Γ(U', qd.ch.W_K1) U'.functionField :=
    functionField_isFractionRing_of_isAffineOpen U' qd.ch.W_K1 qd.ch.hW_K1_aff
  obtain ⟨⟨a, s⟩, hab⟩ := IsLocalization.mk'_surjective (Γ(U', qd.ch.W_K1))⁰ ((U'.germToFunctionField W).hom r)
  have hgb : (U'.germToFunctionField W).hom r =
      (U'.germToFunctionField qd.ch.W_K1).hom a / (U'.germToFunctionField qd.ch.W_K1).hom s.1 := by
    rw [← hab]; exact IsFractionRing.mk'_eq_div s
  have hres_eq : (U'.presheaf.map (homOfLE (inf_le_left : V ≤ W)).op) r *
      (U'.presheaf.map (homOfLE (inf_le_right : V ≤ qd.ch.W_K1)).op) s.1 =
      (U'.presheaf.map (homOfLE (inf_le_right : V ≤ qd.ch.W_K1)).op) a := by
    apply U'.germToFunctionField_injective V
    have hs0 : (U'.germToFunctionField qd.ch.W_K1).hom s.1 ≠ 0 :=
      (map_ne_zero_iff _ (U'.germToFunctionField_injective qd.ch.W_K1)).mpr (nonZeroDivisors.ne_zero s.2)
    have hrl : (U'.germToFunctionField V).hom ((U'.presheaf.map (homOfLE (inf_le_left : V ≤ W)).op) r) =
        (U'.germToFunctionField W).hom r :=
      ConcreteCategory.congr_hom (U'.presheaf.germ_res (homOfLE (inf_le_left : V ≤ W))
        (genericPoint U') (Scheme.genericPoint_mem V)) r
    have hrr (x) : (U'.germToFunctionField V).hom ((U'.presheaf.map (homOfLE (inf_le_right : V ≤ qd.ch.W_K1)).op) x) =
        (U'.germToFunctionField qd.ch.W_K1).hom x :=
      ConcreteCategory.congr_hom (U'.presheaf.germ_res (homOfLE (inf_le_right : V ≤ qd.ch.W_K1))
        (genericPoint U') (Scheme.genericPoint_mem V)) x
    rw [map_mul, hrl, hrr, hrr, hgb, div_mul_cancel₀ _ hs0]
  let ιH := algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))
  have hsN : chartHolNum M 𝔫 c₀ s.1 ≠ 0 := fun h0 ↦ nonZeroDivisors.ne_zero s.2
    (orbitK1ChartToFracℂ_injective M 𝔫 c₀ (by
      change ιH (chartHolNum M 𝔫 c₀ s.1) / ιH (chartHolDen M 𝔫 c₀ s.1) = _
      rw [h0, ιH.map_zero, zero_div, map_zero]))
  have h_inj : ∀ {x : HolomorphicHalfSpaceRing F}, x ≠ 0 → ιH x ≠ 0 :=
    fun hx ↦ (map_ne_zero_iff ιH (IsFractionRing.injective _ _)).mpr hx
  change orbitK1ToFracℂ M 𝔫 c₀ ((U'.germToFunctionField W).hom r) = _
  rw [hgb, map_div₀, orbitK1ToFracℂ_germ, orbitK1ToFracℂ_germ]
  refine div_eq_div_of_nhd_aux (h_inj (chartHolDen_ne_zero M 𝔫 c₀ a)) (h_inj hsN) (h_inj hf₂) ?_
  rw [← ιH.map_mul, ← ιH.map_mul, ← ιH.map_mul, ← ιH.map_mul]
  congr 1; rw [← sub_eq_zero]
  refine holomorphic_eq_zero_of_nhd (τ₀ := τ₁) ?_
  filter_upwards [qd.ch.hW_K1_nhd τ₁ hτ₁_W0, hev] with z hzW0 ⟨hzW, hzr⟩
  have hinf : New.LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point
      (fun w ↦ UpperHalfPlane.ofComplex (z w))).left V := landsIn_inf.2 ⟨hzW, hzW0⟩
  have h_pt := congrArg (fun u ↦ New.PointFn.ofSection u (.of ℂ)
    ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (fun w ↦ UpperHalfPlane.ofComplex (z w))).left) hres_eq
  rw [map_mul] at h_pt
  change New.PointFn.ofSection _ (.of ℂ) _ * New.PointFn.ofSection _ (.of ℂ) _ = _ at h_pt
  rw [PointFn.ofSection_map _ (homOfLE (inf_le_left : V ≤ W)).op hinf,
    PointFn.ofSection_map _ (homOfLE (inf_le_right : V ≤ qd.ch.W_K1)).op hinf,
    PointFn.ofSection_map _ (homOfLE (inf_le_right : V ≤ qd.ch.W_K1)).op hinf] at h_pt
  change (chartHolNum M 𝔫 c₀ a).1 _ * (chartHolDen M 𝔫 c₀ s.1).1 _ * f₂.1 _ -
      f₁.1 _ * ((chartHolDen M 𝔫 c₀ a).1 _ * (chartHolNum M 𝔫 c₀ s.1).1 _) = 0
  rw [(chartHol_eval M 𝔫 c₀ a _ hzW0).2, (chartHol_eval M 𝔫 c₀ s.1 _ hzW0).2, ← h_pt, ← hzr]
  dsimp only [qd]; ring

/-- If `r ∈ Γ(U', W)` evaluates to `f₁ / f₂` whenever `g_cond ≠ 0`, then
`orbitK1ToFracℂ (germ r) = f₁ / f₂`. -/
theorem orbitK1ToFracℂ_germ_eq_div (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    (W : (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).Opens)
    (r : Γ(orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫), W))
    {f₁ f₂ g_cond : HolomorphicHalfSpaceRing F} (hf₂ : f₂ ≠ 0) (hg : g_cond ≠ 0)
    (hev : ∀ τ : HilbertHalfSpace F, g_cond.1 τ ≠ 0 →
      f₂.1 τ ≠ 0 ∧ New.LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ).left W ∧
      New.PointFn.ofSection r (.of ℂ) ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ).left =
        f₁.1 τ / f₂.1 τ) :
    letI := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
    ∃ _ : Nonempty W,
      orbitK1ToFracℂ M 𝔫 c₀ ((orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).germToFunctionField W r) =
        algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F)) f₁ /
          algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F)) f₂ := by
  obtain ⟨τ₁, hτ₁_g, hτ₁_W0⟩ := exists_pt_in_W_and_ne_zero M 𝔫 c₀ hg
  have hg_nhd : ∀ᶠ z : InfinitePlace F → ℂ in 𝓝 (fun w ↦ (τ₁ w : ℂ)),
      g_cond.1 (fun w ↦ UpperHalfPlane.ofComplex (z w)) ≠ 0 :=
    ((g_cond.2.continuousOn _ fun w ↦ (τ₁ w).im_pos).continuousAt
      (isOpen_halfSpaceSet.mem_nhds fun w ↦ (τ₁ w).im_pos)).tendsto.eventually
      (isOpen_ne.mem_nhds (by
        change g_cond.1 (fun w ↦ UpperHalfPlane.ofComplex (τ₁ w : ℂ)) ≠ 0
        rwa [show (fun w ↦ UpperHalfPlane.ofComplex (τ₁ w : ℂ)) = τ₁ from
          funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ₁ w).im_pos]))
  refine orbitK1ToFracℂ_germ_eq_div_nhd M 𝔫 c₀ W r hf₂ τ₁ (hev τ₁ hτ₁_g).2.1 hτ₁_W0 ?_
  filter_upwards [hg_nhd] with z hzg
  obtain ⟨hzf2, hzW, hzr⟩ := hev (fun w ↦ UpperHalfPlane.ofComplex (z w)) hzg
  exact ⟨hzW, by rw [hzr, div_mul_cancel₀ _ hzf2]⟩

/-- Transition ratio of any `New.LineBundle` along `π : U' ⟶ X` lies in
`Algebra.adjoin ℂ (Set.range (orbitK1ToFracℂ M 𝔫 c₀))`. -/
theorem lineBundle_ratio_mem_adjoin_K1 (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    {X : Scheme.{0}} {ι : Type} (π : orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫) ⟶ X)
    (L : New.LineBundle X ι) (i₁ i₂ : ι)
    (v : HilbertHalfSpace F → ι → ℂ)
    (hcoords : ∀ τ, L.IsHomogeneousCoords
      (((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ).left ≫ π) (v τ))
    (f₁ f₂ : HolomorphicHalfSpaceRing F)
    (u : HilbertHalfSpace F → ℂ) (hu : ∀ τ, u τ ≠ 0)
    {C₁ C₂ : ℂ} (hC₁ : C₁ ≠ 0) (hC₂ : C₂ ≠ 0)
    (h₁ : ∀ τ, u τ * v τ i₁ = C₁ * f₁.1 τ) (h₂ : ∀ τ, u τ * v τ i₂ = C₂ * f₂.1 τ) :
    algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F)) f₁ /
        algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F)) f₂ ∈
      Algebra.adjoin ℂ (Set.range (orbitK1ToFracℂ M 𝔫 c₀)) := by
  let ιH := algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))
  by_cases hf₁ : f₁ = 0
  · rw [hf₁, map_zero, zero_div]; exact zero_mem _
  by_cases hf₂ : f₂ = 0
  · rw [hf₂, map_zero, div_zero]; exact zero_mem _
  let W := π ⁻¹ᵁ (L.opens i₂ ⊓ L.opens i₁)
  let r := π.appLE (L.opens i₂ ⊓ L.opens i₁) W le_rfl (lineBundleTransSection L i₂ i₁)
  obtain ⟨hne, hgerm⟩ := orbitK1ToFracℂ_germ_eq_div M 𝔫 c₀ W r
    (f₁ := (C₁ / C₂) • f₁) (f₂ := f₂) (g_cond := f₁ * f₂) hf₂ (mul_ne_zero hf₁ hf₂) fun τ hτ ↦ by
    have hτ₁ : f₁.1 τ ≠ 0 := (mul_ne_zero_iff.mp hτ).1
    have hτ₂ : f₂.1 τ ≠ 0 := (mul_ne_zero_iff.mp hτ).2
    have hv₁ : v τ i₁ ≠ 0 := fun h0 ↦ mul_ne_zero hC₁ hτ₁ (by rw [← h₁ τ, h0, mul_zero])
    have hv₂ : v τ i₂ ≠ 0 := fun h0 ↦ mul_ne_zero hC₂ hτ₂ (by rw [← h₂ τ, h0, mul_zero])
    have hL₁₂ := landsIn_inf.2 ⟨((hcoords τ).landsIn_iff_isUnit i₂).mpr hv₂.isUnit,
      ((hcoords τ).landsIn_iff_isUnit i₁).mpr hv₁.isUnit⟩
    have hW := landsIn_preimage.mpr hL₁₂
    refine ⟨hτ₂, hW, ?_⟩
    rw [show r = π.appLE _ W le_rfl (lineBundleTransSection L i₂ i₁) from rfl,
      PointFn.ofSection_appLE π le_rfl _ hW,
      ofSection_lineBundleTransSection L i₂ i₁ (.of ℂ) _ hL₁₂,
      (hcoords τ).transition_eq_mul_inverse hv₂.isUnit i₁, Ring.inverse_eq_inv', ← div_eq_mul_inv]
    change v τ i₁ / v τ i₂ = (C₁ / C₂ * f₁.1 τ) / f₂.1 τ
    have e1 := h₁ τ; have e2 := h₂ τ
    rw [div_eq_div_iff hv₂ hτ₂]
    refine mul_left_cancel₀ (mul_ne_zero (hu τ) hC₂) ?_
    calc u τ * C₂ * (v τ i₁ * f₂.1 τ) = (u τ * v τ i₁) * (C₂ * f₂.1 τ) := by ring
      _ = (C₁ * f₁.1 τ) * (u τ * v τ i₂) := by rw [e1, ← e2]
      _ = u τ * C₂ * (C₁ / C₂ * f₁.1 τ * v τ i₂) := by field_simp [hC₂]
  have hval : ιH ((C₁ / C₂) • f₁) / ιH f₂ =
      algebraMap ℂ (FractionRing (HolomorphicHalfSpaceRing F)) (C₁ / C₂) * (ιH f₁ / ιH f₂) := by
    rw [Algebra.smul_def, map_mul, mul_div_assoc]; rfl
  rw [hval] at hgerm
  have hmem : algebraMap ℂ _ (C₁ / C₂) * (ιH f₁ / ιH f₂) ∈
      Algebra.adjoin ℂ (Set.range (orbitK1ToFracℂ M 𝔫 c₀)) := by
    rw [← hgerm]; exact Algebra.subset_adjoin ⟨_, rfl⟩
  have heq : ιH f₁ / ιH f₂ =
      algebraMap ℂ _ (C₁ / C₂)⁻¹ * (algebraMap ℂ _ (C₁ / C₂) * (ιH f₁ / ιH f₂)) := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (div_ne_zero hC₁ hC₂), map_one, one_mul]
  rw [heq]; exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) hmem

def rmLevelAbHol (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F)
    (s : OrbitT M c) (ω : OrbitΩ M c) : HolomorphicHalfSpaceRing F :=
  ⟨rmLevelAbFun (P.t c) (M.e c) 1 (M.r c) (M.i c) (s, ω),
    isHolomorphic_rmLevelAbFun (P.t c) (M.he c) one_ne_zero (M.r c) (M.i c) (s, ω)⟩

def torsAbHol (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) (t : MuTorsIdx P 𝔫 c) (s : OrbitT M c) : HolomorphicHalfSpaceRing F :=
  ⟨torsAbFun P 𝔫 c (M.e c) (M.r c) t s, isHolomorphic_torsAbFun (M.he c) (M.r c) t s⟩

private lemma orbitElem_one_one_etaU_and_tors (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (τ : HilbertHalfSpace F) :
    let c := orbitClass 𝔫 c₀ 1
    (M.X c).ηU (orbitElem M 𝔫 c₀ 1 1 • τ) = (M.X c).ηU τ ∧
    ∀ t : TorsIdx P 𝔫 c,
      (rmTorsionComplexPt M 𝔫 c t (orbitElem M 𝔫 c₀ 1 1 • τ)).left ≫
          (rmMTorsionι (M.X c) (torsNorm_ne_zero 𝔫)).left =
        (((M.X c).u τ).expMap (rmPeriodMap τ (torsIdxRep t))).left ≫
          ((M.X c).toFamily ((M.X c).ηU τ)).left := by
  have hmk : (QuotientGroup.mk (orbitG0Rep M 𝔫 c₀ 1) : OrbitG0 M 𝔫 c₀) =
      QuotientGroup.mk (1 : diamondOrbitSubgroup P 𝔫 c₀) :=
    (mk_orbitG0Rep M 𝔫 c₀ 1).trans (QuotientGroup.mk_one _).symm
  have hinv := etaU_and_torsion_eq_of_mk_eq M 𝔫 c₀ hmk 1 τ
  have hτ₂ : (orbitRep P 𝔫 c₀ 1 * ((1 : diamondOrbitSubgroup P 𝔫 c₀) : GL (Fin 2) F)) • τ = τ := by
    rw [orbitRep_one, Subgroup.coe_one, one_mul, one_smul]
  refine ⟨by simpa only [orbitElem, hτ₂] using hinv.1, fun t ↦ ?_⟩
  rw [rmTorsionComplexPt_comp_ι]
  have ht := hinv.2.1 (torsIdxRep t) (torsIdxRep_mem P 𝔫 (orbitClass 𝔫 c₀ 1) t)
  exact ht.trans (congrArg (fun x ↦ (((M.X (orbitClass 𝔫 c₀ 1)).u x).expMap
    (rmPeriodMap x (torsIdxRep t))).left ≫
    ((M.X (orbitClass 𝔫 c₀ 1)).toFamily ((M.X (orbitClass 𝔫 c₀ 1)).ηU x)).left) hτ₂)

theorem rmLevelAbHol_div_mem_adjoin_K1 (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (ω : OrbitΩ M c₀) (s₁ s₂ : OrbitT M c₀) :
    algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))
        (rmLevelAbHol M c₀ s₁ ω) /
      algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))
        (rmLevelAbHol M c₀ s₂ ω) ∈
      Algebra.adjoin ℂ (Set.range (orbitK1ToFracℂ M 𝔫 c₀)) := by
  suffices H : ∀ (c : NarrowClassGroup F), c = orbitClass 𝔫 c₀ 1 →
      ∀ (ω : OrbitΩ M c) (s₁ s₂ : OrbitT M c),
        algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))
            (rmLevelAbHol M c s₁ ω) /
          algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))
            (rmLevelAbHol M c s₂ ω) ∈
          Algebra.adjoin ℂ (Set.range (orbitK1ToFracℂ M 𝔫 c₀)) from
    H c₀ (orbitClass_one 𝔫 c₀).symm ω s₁ s₂
  rintro _ rfl ω s₁ s₂
  let c := orbitClass 𝔫 c₀ 1
  let π : orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫) ⟶ (M.C c).scheme.left :=
    ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).proj (Sum.inl (1, 1))).left ≫ (M.X c).U_ab.ι
  have hpt (τ : HilbertHalfSpace F) :
      ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ).left ≫ π = ((M.C c).point τ).left := by
    dsimp only [π]; rw [← Category.assoc, ← Over.comp_left, ReducedClosure.point_comp_proj]
    change (M.X c).ηU (orbitElem M 𝔫 c₀ 1 1 • τ) ≫ (M.X c).U_ab.ι = _
    rw [(orbitElem_one_one_etaU_and_tors M 𝔫 c₀ τ).1, (M.X c).ηU_eq]
  obtain ⟨C₁, hC₁, h1⟩ := exists_rmLevelAbFun_const (P.t c) (M.he c) one_ne_zero (M.hr c).pos.ne' (M.i c) ω s₁
  obtain ⟨C₂, hC₂, h2⟩ := exists_rmLevelAbFun_const (P.t c) (M.he c) one_ne_zero (M.hr c).pos.ne' (M.i c) ω s₂
  exact lineBundle_ratio_mem_adjoin_K1 M 𝔫 c₀ π (levelCoordBundle (M.C c) ω) s₁ s₂
    (fun τ s ↦ rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ s
      (rmLevelLift (P.t c) (M.e c) (M.r c ^ M.i c * (M.r c * M.r c * 1)) τ ω))
    (fun τ ↦ by
      rw [hpt τ]
      exact isHomogeneousCoords_rmLevelClosure_point (P.t c) (M.he c)
        odd_one (M.hr c) (by have := M.hr3 c; omega) (M.i c) M.ιO (M.C c) τ ω)
    (rmLevelAbHol M c s₁ ω) (rmLevelAbHol M c s₂ ω)
    (fun τ ↦ rmLevelUnitFactor (P.t c) (M.e c) 1 (M.r c) (M.i c) ω τ)
    (rmLevelUnitFactor_ne_zero _ _ _ _ _ _) hC₁ hC₂ h1 h2

omit [NumberField.IsTotallyReal F] in
private lemma torsIdxRep_muTorsToTorsIdx_sub_mem (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) (t : MuTorsIdx P 𝔫 c) :
    torsIdxRep (muTorsToTorsIdx P 𝔫 c t) - ![0, muTorsRep t] ∈
      polarizationLattice (P.t c : FractionalIdeal (𝓞 F)⁰ F) := by
  have hq := (Submodule.Quotient.mk_surjective _ (muTorsToTorsIdx P 𝔫 c t)).choose_spec
  have hmem_z : ![(0 : F), muTorsRep t] ∈ torsSubmod P 𝔫 c := by
    rw [torsSubmod, Submodule.mem_comap, LinearMap.smul_apply, LinearMap.id_apply,
      Submodule.restrictScalars_mem, mem_polarizationLattice]
    refine ⟨by simp, ?_⟩
    have hm := muTorsRep_torsNorm_mem P 𝔫 c t
    change _ ∈ muTorsFracIdeal P c at hm; rw [muTorsFracIdeal] at hm; simpa using hm
  have hmk : Submodule.Quotient.mk (⟨![0, muTorsRep t], hmem_z⟩ : torsSubmod P 𝔫 c) =
      muTorsToTorsIdx P 𝔫 c t := by
    have hconv := congrArg (muTorsToTorsIdx P 𝔫 c) (muTorsRep_mk_sub_mem P 𝔫 c t)
    rwa [muTorsToTorsIdx, LinearMap.toAddMonoidHom_coe, Submodule.liftQ_apply] at hconv
  have hsub := (Submodule.Quotient.eq _).mp (hq.trans hmk.symm)
  exact hsub

private lemma hasFieldCoords_rmFamily {P₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P₀ p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P₀ e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P₀ he hn hr hr1 i ιO}
    (X : RMConcreteFamily P₀ he hn hr hr1 i ιO C) (τ : HilbertHalfSpace F) (z : RMComplexSpace F) :
    X.N_U.IsHomogeneousCoords
      (atGeneric (X.u τ).expMap z ≫ ((Over.mapPullbackAdj (X.ηU τ)).counit.app X.A_U).left)
      (fun s ↦ rmLevelThetaCoord P₀ e n r τ s z) :=
  (X.u_theta τ).hasFieldCoords z

theorem torsAbHol_div_mem_adjoin_K1 (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (t : MuTorsIdx P 𝔫 c₀) (s₁ s₂ : OrbitT M c₀) :
    algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))
        (torsAbHol M 𝔫 c₀ t s₁) /
      algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))
        (torsAbHol M 𝔫 c₀ t s₂) ∈
      Algebra.adjoin ℂ (Set.range (orbitK1ToFracℂ M 𝔫 c₀)) := by
  suffices H : ∀ (c : NarrowClassGroup F), c = orbitClass 𝔫 c₀ 1 →
      ∀ (t : MuTorsIdx P 𝔫 c) (s₁ s₂ : OrbitT M c),
        algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))
            (torsAbHol M 𝔫 c t s₁) /
          algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))
            (torsAbHol M 𝔫 c t s₂) ∈
          Algebra.adjoin ℂ (Set.range (orbitK1ToFracℂ M 𝔫 c₀)) from
    H c₀ (orbitClass_one 𝔫 c₀).symm t s₁ s₂
  rintro _ rfl t s₁ s₂
  let c := orbitClass 𝔫 c₀ 1
  let t_idx : ↥(muLine P 𝔫 c) := ⟨muTorsToTorsIdx P 𝔫 c t, t, rfl⟩
  let π : orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫) ⟶ (M.X c).A_U.left :=
    ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).proj (Sum.inr ⟨(1, 1), t_idx⟩)).left ≫
      (rmMTorsionι (M.X c) (torsNorm_ne_zero 𝔫)).left
  have hpt (τ : HilbertHalfSpace F) :
      ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ).left ≫ π =
        atGeneric ((M.X c).u τ).expMap (rmPeriodMap τ ![0, muTorsRep t]) ≫
          ((Over.mapPullbackAdj ((M.X c).ηU τ)).counit.app (M.X c).A_U).left := by
    dsimp only [π]; rw [← Category.assoc, ← Over.comp_left, ReducedClosure.point_comp_proj]
    change (rmTorsionComplexPt M 𝔫 c (muTorsToTorsIdx P 𝔫 c t) (orbitElem M 𝔫 c₀ 1 1 • τ)).left ≫
      (rmMTorsionι (M.X c) (torsNorm_ne_zero 𝔫)).left = _
    rw [(orbitElem_one_one_etaU_and_tors M 𝔫 c₀ τ).2 (muTorsToTorsIdx P 𝔫 c t)]
    have hdiff : rmPeriodMap τ (torsIdxRep (muTorsToTorsIdx P 𝔫 c t)) -
        rmPeriodMap τ ![0, muTorsRep t] ∈ ((M.X c).u τ).lattice := by
      rw [(M.X c).u_lattice τ, ← map_sub]
      exact ⟨_, torsIdxRep_muTorsToTorsIdx_sub_mem P 𝔫 c t, rfl⟩
    have hexp : ((M.X c).u τ).expMap (rmPeriodMap τ (torsIdxRep (muTorsToTorsIdx P 𝔫 c t))) =
        ((M.X c).u τ).expMap (rmPeriodMap τ ![0, muTorsRep t]) := by
      rw [← sub_eq_zero, ← map_sub]; exact (((M.X c).u τ).eq_zero_iff _).mp hdiff
    rw [hexp]; rfl
  have hcoords (τ : HilbertHalfSpace F) :
      (M.X c).N_U.IsHomogeneousCoords (((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ).left ≫ π)
        (fun s ↦ rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ s (rmPeriodMap τ ![0, muTorsRep t])) :=
    (hpt τ).symm ▸ hasFieldCoords_rmFamily (M.X c) τ (rmPeriodMap τ ![0, muTorsRep t])
  exact lineBundle_ratio_mem_adjoin_K1 M 𝔫 c₀ π (M.X c).N_U s₁ s₂
    (fun τ s ↦ rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ s (rmPeriodMap τ ![0, muTorsRep t]))
    hcoords (torsAbHol M 𝔫 c t s₁) (torsAbHol M 𝔫 c t s₂)
    (fun τ ↦ rmShiftScaleFactor (M.e c) (M.r c * M.r c * 1) 0 (muTorsRep t) τ)
    (rmShiftScaleFactor_ne_zero _ _ _ _) (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
    (rmLevelThetaCoord_muTorsRep_eq_torsAbFun P 𝔫 c (M.he c) (M.hr c) t s₁)
    (rmLevelThetaCoord_muTorsRep_eq_torsAbFun P 𝔫 c (M.he c) (M.hr c) t s₂)

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
