module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtChartTriv
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtDivisorSetup
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtChartNorm
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtY0Integrality
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ring

/-!
# Chart Overlap Ratio Compatibility (`evChart_ext_res_ratio`)

Proves `evChart_ext_res_ratio`: if `s ∈ Γ(Y0ℂ, W_ℂ ep j.1)` and `t ∈ Γ(Y0ℂ, W_ℂ ep k.1)`
satisfy `s|_{W_j ⊓ W_k} = (extRatioA ep j k.1)^D|_{W_j ⊓ W_k} * t|_{W_j ⊓ W_k}`, then
`(evChart_ext ep j s).eval hzj = (h_k(τ) / h_j(τ))^D * (evChart_ext ep k t).eval hzk` on
`V_chart ep j.1 ∩ V_chart ep k.1`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsLocalRing Limits NumberField
  NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry TopologicalSpace
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame New New.PointFn
open scoped Classical nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section ChartOverlapRatio

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

attribute [local instance] extOAlgebraℂ

theorem evChart_ext_res_ratio (ep : ExtParams P 𝔫 cl) (j k : ExtNonemptyIdx ep) (D : ℕ)
    (s : Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1)) (t : Γ(Y0ℂ (C_ext_O ep), W_ℂ ep k.1))
    (hres : (Y0ℂ (C_ext_O ep)).presheaf.map
        (homOfLE (inf_le_left : W_ℂ ep j.1 ⊓ W_ℂ ep k.1 ≤ W_ℂ ep j.1)).op s =
      ((Y0ℂ (C_ext_O ep)).presheaf.map
          (homOfLE (inf_le_left : W_ℂ ep j.1 ⊓ W_ℂ ep k.1 ≤ W_ℂ ep j.1)).op
          (extRatioA ep j k.1)) ^ D *
        (Y0ℂ (C_ext_O ep)).presheaf.map
          (homOfLE (inf_le_right : W_ℂ ep j.1 ⊓ W_ℂ ep k.1 ≤ W_ℂ ep k.1)).op t)
    {z : InfinitePlace F → ℂ} (hzj : z ∈ V_chart ep j.1) (hzk : z ∈ V_chart ep k.1) :
    let τ : HilbertHalfSpace F := fun p ↦ UpperHalfPlane.ofComplex (z p)
    (evChart_ext ep j s).eval hzj =
      ((rmExtNullForm ep k.1).1 τ / (rmExtNullForm ep j.1).1 τ) ^ D *
        (evChart_ext ep k t).eval hzk := by
  intro τ
  by_contra hne
  let ratioFn (u : InfinitePlace F → ℂ) : ℂ :=
    extendZero F (V_chart ep j.1) (evChart_ext ep j (extRatioA ep j k.1 ^ D)).1 u
  have hrat_val {u : InfinitePlace F → ℂ} (huj : u ∈ V_chart ep j.1) :
      ratioFn u = ((rmExtNullForm ep k.1).1 (fun p ↦ UpperHalfPlane.ofComplex (u p)) /
        (rmExtNullForm ep j.1).1 (fun p ↦ UpperHalfPlane.ofComplex (u p))) ^ D := by
    dsimp only [ratioFn]
    rw [extendZero_apply_of_mem _ huj]
    change (evChart_ext ep j (extRatioA ep j k.1 ^ D)).eval huj = _
    rw [map_pow, HolomorphicOnOpen.eval_pow, extRatioA_eval ep j k.1 huj]
  have hdiff_cont : ContinuousAt (fun u ↦
      extendZero F (V_chart ep j.1) (evChart_ext ep j s).1 u -
        ratioFn u * extendZero F (V_chart ep k.1) (evChart_ext ep k t).1 u) z :=
    ((evChart_ext ep j s).2.continuousOn.continuousAt
      ((isOpen_V_chart ep j.1).mem_nhds hzj)).sub
      (((evChart_ext ep j (extRatioA ep j k.1 ^ D)).2.continuousOn.continuousAt
        ((isOpen_V_chart ep j.1).mem_nhds hzj)).mul
        ((evChart_ext ep k t).2.continuousOn.continuousAt
          ((isOpen_V_chart ep k.1).mem_nhds hzk)))
  have hdiff_ne : extendZero F (V_chart ep j.1) (evChart_ext ep j s).1 z -
      ratioFn z * extendZero F (V_chart ep k.1) (evChart_ext ep k t).1 z ≠ 0 := by
    rw [extendZero_apply_of_mem _ hzj, extendZero_apply_of_mem _ hzk, hrat_val hzj]
    exact sub_ne_zero.mpr hne
  have hopen_int : IsOpen (V_chart ep j.1 ∩ V_chart ep k.1) :=
    (isOpen_V_chart ep j.1).inter (isOpen_V_chart ep k.1)
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (hopen_int.mem_nhds ⟨hzj, hzk⟩) (hdiff_cont.eventually_ne hdiff_ne))
  have : AlgebraicGeometry.IsIntegral (Y0ℂ (C_ext_O ep)) := isIntegral_Y0ℂ_ext ep
  have : IsDomain Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1) :=
    have := j.2
    ((Y0ℂ (C_ext_O ep)).germToFunctionField_injective (W_ℂ ep j.1)).isDomain _
  have : IsDomain Γ(Y0ℂ (C_ext_O ep), W_ℂ ep k.1) :=
    have := k.2
    ((Y0ℂ (C_ext_O ep)).germToFunctionField_injective (W_ℂ ep k.1)).isDomain _
  let _ := ((ν0ℂ ep).appLE (V_ℂ ep j.1) (W_ℂ ep j.1) (W_ℂ_eq_preimage_V_ℂ ep j.1).le).hom.toAlgebra
  obtain ⟨_, q₁, p₁, hq₁, h₁⟩ := exists_integral_and_denom_W_ℂ ep j s
  let _ := ((ν0ℂ ep).appLE (V_ℂ ep k.1) (W_ℂ ep k.1) (W_ℂ_eq_preimage_V_ℂ ep k.1).le).hom.toAlgebra
  obtain ⟨_, q₂, p₂, hq₂, h₂⟩ := exists_integral_and_denom_W_ℂ ep k t
  obtain ⟨z₁, hz₁_ball, hz₁j, _⟩ := holomorphic_nz_of_ne_zero_V_O ep j.1 q₁ hq₁ z hzj r hr
  have hz₁k : z₁ ∈ V_chart ep k.1 := (hr_sub hz₁_ball).1.2
  have hq₁_cont : ContinuousAt
      (extendZero F (V_chart ep j.1)
        (evC_ext ep j.1 ((pC_extℂ ep).app (V_O ep j.1) q₁)).1) z₁ :=
    (evC_ext ep j.1 _).2.continuousOn.continuousAt ((isOpen_V_chart ep j.1).mem_nhds hz₁j)
  have hq₁_nz' : extendZero F (V_chart ep j.1)
      (evC_ext ep j.1 ((pC_extℂ ep).app (V_O ep j.1) q₁)).1 z₁ ≠ 0 := by
    rwa [extendZero_apply_of_mem _ hz₁j]
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem
    (Metric.isOpen_ball.mem_nhds hz₁_ball) (hq₁_cont.eventually_ne hq₁_nz'))
  obtain ⟨z₂, hz₂_ball, hz₂k, hq₂_nz⟩ :=
    holomorphic_nz_of_ne_zero_V_O ep k.1 q₂ hq₂ z₁ hz₁k r₁ hr₁
  have hz₂r : z₂ ∈ Metric.ball z r := (hr₁_sub hz₂_ball).1
  have hz₂j : z₂ ∈ V_chart ep j.1 := (hr_sub hz₂r).1.1
  have hq₁_z₂ : (evC_ext ep j.1 ((pC_extℂ ep).app (V_O ep j.1) q₁)).eval hz₂j ≠ 0 := by
    have h := (hr₁_sub hz₂_ball).2
    rw [Set.mem_ofPred_eq, extendZero_apply_of_mem _ hz₂j] at h
    exact h
  let τ₂ : HilbertHalfSpace F := fun p ↦ UpperHalfPlane.ofComplex (z₂ p)
  let x_pt : (C_ext_O ep).scheme.left := ((C_ext_O ep).point τ₂).left (closedPoint ℂ)
  have hx_ptj : x_pt ∈ V_O ep j.1 := by
    have hl := ptC_of_V_chart_landsIn ep j.1 hz₂j
    rw [V_ℂ, landsIn_preimage] at hl
    change LandsIn (ptC_of_V_chart ep z₂ ≫ pC_extℂ ep) (V_O ep j.1) at hl
    rw [ptC_of_V_chart_fst] at hl; exact landsIn_iff_mem.mp hl
  have hx_ptk : x_pt ∈ V_O ep k.1 := by
    have hl := ptC_of_V_chart_landsIn ep k.1 hz₂k
    rw [V_ℂ, landsIn_preimage] at hl
    change LandsIn (ptC_of_V_chart ep z₂ ≫ pC_extℂ ep) (V_O ep k.1) at hl
    rw [ptC_of_V_chart_fst] at hl; exact landsIn_iff_mem.mp hl
  obtain ⟨f₁, f₂, heq_A, hx_ptA⟩ :=
    AlgebraicGeometry.exists_basicOpen_le_affine_inter (isAffineOpen_V_O ep j.1)
      (isAffineOpen_V_O ep k.1) x_pt ⟨hx_ptj, hx_ptk⟩
  let A : (C_ext_O ep).scheme.left.Opens := (C_ext_O ep).scheme.left.basicOpen f₁
  have hA_aff : IsAffineOpen A := (isAffineOpen_V_O ep j.1).basicOpen f₁
  have hAj : A ≤ V_O ep j.1 := Scheme.basicOpen_le _ _
  have hAk : A ≤ V_O ep k.1 := by
    rw [show A = (C_ext_O ep).scheme.left.basicOpen f₁ from rfl, heq_A]
    exact Scheme.basicOpen_le _ _
  let A_ℂ : (C_ext_ℂ ep).Opens := pC_extℂ ep ⁻¹ᵁ A
  let W_A : (Y0ℂ (C_ext_O ep)).Opens := pY0ℂ ep ⁻¹ᵁ (ν0Ext (C_ext_O ep) ⁻¹ᵁ A)
  have hA_ℂj : A_ℂ ≤ V_ℂ ep j.1 := Scheme.Hom.preimage_mono _ hAj
  have hA_ℂk : A_ℂ ≤ V_ℂ ep k.1 := Scheme.Hom.preimage_mono _ hAk
  have hWA_j : W_A ≤ W_ℂ ep j.1 := by
    rw [W_ℂ_eq_preimage_V_ℂ, show W_A = ν0ℂ ep ⁻¹ᵁ A_ℂ from by
      rw [show A_ℂ = pC_extℂ ep ⁻¹ᵁ A from rfl, ← Scheme.Hom.comp_preimage, ν0ℂ_fst]; rfl]
    exact Scheme.Hom.preimage_mono _ hA_ℂj
  have hWA_k : W_A ≤ W_ℂ ep k.1 := by
    rw [W_ℂ_eq_preimage_V_ℂ, show W_A = ν0ℂ ep ⁻¹ᵁ A_ℂ from by
      rw [show A_ℂ = pC_extℂ ep ⁻¹ᵁ A from rfl, ← Scheme.Hom.comp_preimage, ν0ℂ_fst]; rfl]
    exact Scheme.Hom.preimage_mono _ hA_ℂk
  have hWA_le : W_A ≤ ν0ℂ ep ⁻¹ᵁ A_ℂ := by
    rw [show A_ℂ = pC_extℂ ep ⁻¹ᵁ A from rfl, ← Scheme.Hom.comp_preimage, ν0ℂ_fst]; rfl
  let resJ := (C_ext_ℂ ep).presheaf.map (homOfLE hA_ℂj).op
  let resK := (C_ext_ℂ ep).presheaf.map (homOfLE hA_ℂk).op
  let resWJ := (Y0ℂ (C_ext_O ep)).presheaf.map (homOfLE hWA_j).op
  let resWK := (Y0ℂ (C_ext_O ep)).presheaf.map (homOfLE hWA_k).op
  have hst_WA : resWJ s = resWJ (extRatioA ep j k.1) ^ D * resWK t := by
    have hinf : W_A ≤ W_ℂ ep j.1 ⊓ W_ℂ ep k.1 := le_inf hWA_j hWA_k
    have h := congrArg ((Y0ℂ (C_ext_O ep)).presheaf.map (homOfLE hinf).op) hres
    have hwj (x : Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1)) :
        resWJ x = (Y0ℂ (C_ext_O ep)).presheaf.map (homOfLE hinf).op
          ((Y0ℂ (C_ext_O ep)).presheaf.map (homOfLE inf_le_left).op x) := by
      dsimp only [resWJ]
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]; rfl
    have hwk (x : Γ(Y0ℂ (C_ext_O ep), W_ℂ ep k.1)) :
        resWK x = (Y0ℂ (C_ext_O ep)).presheaf.map (homOfLE hinf).op
          ((Y0ℂ (C_ext_O ep)).presheaf.map (homOfLE inf_le_right).op x) := by
      dsimp only [resWK]
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]; rfl
    rw [hwj s, hwj (extRatioA ep j k.1), hwk t]
    rw [h, map_mul, map_pow]
  have hnatJ (x : Γ(C_ext_ℂ ep, V_ℂ ep j.1)) :
      ((ν0ℂ ep).appLE A_ℂ W_A hWA_le).hom (resJ.hom x) =
        resWJ.hom (((ν0ℂ ep).appLE (V_ℂ ep j.1) (W_ℂ ep j.1) (W_ℂ_eq_preimage_V_ℂ ep j.1).le).hom x) := by
    change (resJ ≫ (ν0ℂ ep).appLE A_ℂ W_A hWA_le).hom x =
      ((ν0ℂ ep).appLE (V_ℂ ep j.1) (W_ℂ ep j.1) _ ≫ resWJ).hom x
    congr 1; simp only [resJ, resWJ, Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
  have hnatK (x : Γ(C_ext_ℂ ep, V_ℂ ep k.1)) :
      ((ν0ℂ ep).appLE A_ℂ W_A hWA_le).hom (resK.hom x) =
        resWK.hom (((ν0ℂ ep).appLE (V_ℂ ep k.1) (W_ℂ ep k.1) (W_ℂ_eq_preimage_V_ℂ ep k.1).le).hom x) := by
    change (resK ≫ (ν0ℂ ep).appLE A_ℂ W_A hWA_le).hom x =
      ((ν0ℂ ep).appLE (V_ℂ ep k.1) (W_ℂ ep k.1) _ ≫ resWK).hom x
    congr 1; simp only [resK, resWK, Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
  have h_num_eq :
      resJ.hom ((pC_extℂ ep).app (V_O ep j.1) q₁) * resJ.hom (extRatioC ep j k.1 ^ D) * resK.hom p₂ =
        resK.hom ((pC_extℂ ep).app (V_O ep k.1) q₂) * resJ.hom p₁ := by
    refine algebraMap_affine_W_ℂ_injective ep A hA_aff rfl ?_
    rw [map_mul, map_mul, map_mul, hnatJ, hnatJ, hnatK, hnatK, hnatJ]
    have h₁' : resWJ.hom (((ν0ℂ ep).appLE (V_ℂ ep j.1) (W_ℂ ep j.1)
          (W_ℂ_eq_preimage_V_ℂ ep j.1).le).hom ((pC_extℂ ep).app (V_O ep j.1) q₁)) *
        resWJ.hom s = resWJ.hom (((ν0ℂ ep).appLE (V_ℂ ep j.1) (W_ℂ ep j.1)
          (W_ℂ_eq_preimage_V_ℂ ep j.1).le).hom p₁) := by
      rw [← map_mul]; exact congrArg resWJ.hom h₁
    have h₂' : resWK.hom (((ν0ℂ ep).appLE (V_ℂ ep k.1) (W_ℂ ep k.1)
          (W_ℂ_eq_preimage_V_ℂ ep k.1).le).hom ((pC_extℂ ep).app (V_O ep k.1) q₂)) *
        resWK.hom t = resWK.hom (((ν0ℂ ep).appLE (V_ℂ ep k.1) (W_ℂ ep k.1)
          (W_ℂ_eq_preimage_V_ℂ ep k.1).le).hom p₂) := by
      rw [← map_mul]; exact congrArg resWK.hom h₂
    have hrat_eq : resWJ.hom (((ν0ℂ ep).appLE (V_ℂ ep j.1) (W_ℂ ep j.1)
          (W_ℂ_eq_preimage_V_ℂ ep j.1).le).hom (extRatioC ep j k.1 ^ D)) =
        resWJ (extRatioA ep j k.1) ^ D := by
      rw [map_pow, map_pow]; rfl
    rw [hrat_eq, ← h₁', ← h₂', hst_WA]; ring
  have hlA : LandsIn (ptC_of_V_chart ep z₂) A_ℂ := by
    rw [show A_ℂ = pC_extℂ ep ⁻¹ᵁ A from rfl, landsIn_preimage, ptC_of_V_chart_fst]
    exact landsIn_iff_mem.mpr hx_ptA
  have hofJ (x : Γ(C_ext_ℂ ep, V_ℂ ep j.1)) :
      ofSection (resJ.hom x) (.of ℂ) (ptC_of_V_chart ep z₂) = (evC_ext ep j.1 x).eval hz₂j := by
    have hap := (PointFn.ofSection_appLE (𝟙 (C_ext_ℂ ep)) hA_ℂj x hlA).symm
    change _ = ofSection (resJ.hom x) (.of ℂ) (ptC_of_V_chart ep z₂) at hap
    rw [Category.comp_id] at hap; exact hap.symm
  have hofK (x : Γ(C_ext_ℂ ep, V_ℂ ep k.1)) :
      ofSection (resK.hom x) (.of ℂ) (ptC_of_V_chart ep z₂) = (evC_ext ep k.1 x).eval hz₂k := by
    have hap := (PointFn.ofSection_appLE (𝟙 (C_ext_ℂ ep)) hA_ℂk x hlA).symm
    change _ = ofSection (resK.hom x) (.of ℂ) (ptC_of_V_chart ep z₂) at hap
    rw [Category.comp_id] at hap; exact hap.symm
  have h_of_eq :
      (evC_ext ep j.1 ((pC_extℂ ep).app (V_O ep j.1) q₁)).eval hz₂j *
          (evC_ext ep j.1 (extRatioC ep j k.1 ^ D)).eval hz₂j *
          (evC_ext ep k.1 p₂).eval hz₂k =
        (evC_ext ep k.1 ((pC_extℂ ep).app (V_O ep k.1) q₂)).eval hz₂k *
          (evC_ext ep j.1 p₁).eval hz₂j := by
    rw [← hofJ, ← hofJ, ← hofK, ← hofK, ← hofJ]
    rw [ofSection_eq hlA, ofSection_eq hlA, ofSection_eq hlA, ofSection_eq hlA, ofSection_eq hlA,
      ← map_mul (evalSection _ hlA).hom, ← map_mul (evalSection _ hlA).hom,
      ← map_mul (evalSection _ hlA).hom, h_num_eq, map_mul (evalSection _ hlA).hom]
  have hs_eval := congrArg (fun h : HolomorphicOnOpen F _ ↦ h.eval hz₂j)
    ((exists_holomorphic_extension_W_ℂ ep j s).choose_spec q₁ p₁ hq₁ h₁)
  have ht_eval := congrArg (fun h : HolomorphicOnOpen F _ ↦ h.eval hz₂k)
    ((exists_holomorphic_extension_W_ℂ ep k t).choose_spec q₂ p₂ hq₂ h₂)
  change (evC_ext ep j.1 ((pC_extℂ ep).app (V_O ep j.1) q₁)).eval hz₂j *
      (evChart_ext ep j s).eval hz₂j = (evC_ext ep j.1 p₁).eval hz₂j at hs_eval
  change (evC_ext ep k.1 ((pC_extℂ ep).app (V_O ep k.1) q₂)).eval hz₂k *
      (evChart_ext ep k t).eval hz₂k = (evC_ext ep k.1 p₂).eval hz₂k at ht_eval
  have heq_z₂ : (evChart_ext ep j s).eval hz₂j =
      ((rmExtNullForm ep k.1).1 τ₂ / (rmExtNullForm ep j.1).1 τ₂) ^ D *
        (evChart_ext ep k t).eval hz₂k := by
    apply mul_left_cancel₀ (mul_ne_zero hq₁_z₂ hq₂_nz)
    have hratC : (evC_ext ep j.1 (extRatioC ep j k.1 ^ D)).eval hz₂j =
        ((rmExtNullForm ep k.1).1 τ₂ / (rmExtNullForm ep j.1).1 τ₂) ^ D := by
      rw [map_pow, HolomorphicOnOpen.eval_pow, extRatioC_eval ep j k.1 hz₂j]
    calc (evC_ext ep j.1 ((pC_extℂ ep).app (V_O ep j.1) q₁)).eval hz₂j *
          (evC_ext ep k.1 ((pC_extℂ ep).app (V_O ep k.1) q₂)).eval hz₂k *
          (evChart_ext ep j s).eval hz₂j
        = (evC_ext ep k.1 ((pC_extℂ ep).app (V_O ep k.1) q₂)).eval hz₂k * (evC_ext ep j.1 p₁).eval hz₂j := by
            rw [← hs_eval]; ring
      _ = (evC_ext ep j.1 ((pC_extℂ ep).app (V_O ep j.1) q₁)).eval hz₂j *
            (evC_ext ep j.1 (extRatioC ep j k.1 ^ D)).eval hz₂j *
            ((evC_ext ep k.1 ((pC_extℂ ep).app (V_O ep k.1) q₂)).eval hz₂k *
              (evChart_ext ep k t).eval hz₂k) := by rw [← h_of_eq, ht_eval]
      _ = _ := by rw [hratC]; ring
  have hdiff_z₂ := (hr_sub hz₂r).2
  simp only [Set.mem_ofPred_eq, extendZero_apply_of_mem _ hz₂j,
    extendZero_apply_of_mem _ hz₂k, hrat_val hz₂j] at hdiff_z₂
  exact hdiff_z₂ (sub_eq_zero.mpr heq_z₂)

end ChartOverlapRatio

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
