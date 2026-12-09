module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtAnalyticMap
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtChartTriv
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtChartInj
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtChartNorm
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtOverlapRatio
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtY0Integrality
import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ChartDensity
import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.SubgroupKoecher
import Lib.HilbertModularForms.Silliman.Rationality.RatioStabilizer
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Analytic Evaluation Maps `an_ext_sub` and `an_ext` (`ExtAnalyticEval`)

1. `anFun_ℂ`: glues chartwise evaluations `(evChart_ext ep j (extractRatio_ℂ ep D j s)) * h_j^D`
   into a global `HolomorphicHalfSpaceRing F` function via `evChart_ext_res_ratio`.
2. `anFun_ℂ_mem_extTheta` and `anFun_ℂ_mem_Γ₀`: `anFun_ℂ ep hD s` is a classical subgroup form
   for `extThetaLevelGroup ep`, and when `D = extIndexInOne ep * d`, for `pkg.Γ₀` too.
3. `an_ext_sub` and `an_ext`: injective `ℂ`-linear analytification maps on global sections of
   `L0ℂ (C_ext_O ep) ^⊗ D`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter Limits NumberField NumberField.InfinitePlace
  Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame New New.PointFn
open scoped Classical Matrix nonZeroDivisors NumberField TensorProduct Topology

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section AnalyticEvaluation

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

attribute [local instance] extOAlgebraℂ

def anFun_val (ep : ExtParams P 𝔫 cl) {D : ℕ}
    (s : Γ((TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj, ⊤)) (τ : HilbertHalfSpace F) : ℂ :=
  let hcov := V_chart_cover_halfSpace ep (fun p ↦ (τ p).im_pos)
  (evChart_ext ep hcov.choose (extractRatio_ℂ ep D hcov.choose s)).eval hcov.choose_spec *
    (rmExtNullForm ep hcov.choose.1).1 τ ^ D

lemma anFun_val_eq_chart (ep : ExtParams P 𝔫 cl) {D : ℕ} (hD : 0 < D)
    (s : Γ((TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj, ⊤)) (j : ExtNonemptyIdx ep)
    {z : InfinitePlace F → ℂ} (hzj : z ∈ V_chart ep j.1) :
    anFun_val ep s (fun p ↦ UpperHalfPlane.ofComplex (z p)) =
      (evChart_ext ep j (extractRatio_ℂ ep D j s)).eval hzj *
        (rmExtNullForm ep j.1).1 (fun p ↦ UpperHalfPlane.ofComplex (z p)) ^ D := by
  let τ : HilbertHalfSpace F := fun p ↦ UpperHalfPlane.ofComplex (z p)
  let z' : InfinitePlace F → ℂ := fun p ↦ (τ p : ℂ)
  have hz' : z' ∈ halfSpaceSet F := fun p ↦ (τ p).im_pos
  have hz_eq : z' = z := funext fun p ↦ by
    change (UpperHalfPlane.ofComplex (z p) : ℂ) = z p
    simp [UpperHalfPlane.ofComplex_apply_of_im_pos (hzj.1 p)]
  let j' := (V_chart_cover_halfSpace ep hz').choose
  have hzj'_raw : z' ∈ V_chart ep j'.1 := (V_chart_cover_halfSpace ep hz').choose_spec
  have hzj' : z ∈ V_chart ep j'.1 := hz_eq ▸ hzj'_raw
  have hres := evChart_ext_res_ratio ep j' j D (extractRatio_ℂ ep D j' s) (extractRatio_ℂ ep D j s)
    (extractRatio_ℂ_compat ep hD j' j s) hzj' hzj
  have hval_eq : (evChart_ext ep j' (extractRatio_ℂ ep D j' s)).eval hzj'_raw =
      (evChart_ext ep j' (extractRatio_ℂ ep D j' s)).eval hzj' := by congr 1
  change (evChart_ext ep j' (extractRatio_ℂ ep D j' s)).eval hzj'_raw *
      (rmExtNullForm ep j'.1).1 τ ^ D = _
  rw [hval_eq, hres, div_pow, mul_right_comm, div_mul_cancel₀ _ (pow_ne_zero D hzj'.2),
    mul_comm]

/-- Global holomorphic function on `ℍ^F` glueing chartwise ratios of `s`. -/
def anFun_ℂ (ep : ExtParams P 𝔫 cl) {D : ℕ} (hD : 0 < D)
    (s : Γ((TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj, ⊤)) : HolomorphicHalfSpaceRing F :=
  ⟨anFun_val ep s, fun z₀ hz₀ ↦ by
    let j := (V_chart_cover_halfSpace ep hz₀).choose
    have hz₀j : z₀ ∈ V_chart ep j.1 := (V_chart_cover_halfSpace ep hz₀).choose_spec
    have h1 : DifferentiableAt ℂ
        (extendZero F (V_chart ep j.1) (evChart_ext ep j (extractRatio_ℂ ep D j s)).1) z₀ :=
      ((evChart_ext ep j (extractRatio_ℂ ep D j s)).2 z₀ hz₀j).differentiableAt
        ((isOpen_V_chart ep j.1).mem_nhds hz₀j)
    have h2 : DifferentiableAt ℂ (fun z ↦ (rmExtNullForm ep j.1).1
        (fun p ↦ UpperHalfPlane.ofComplex (z p)) ^ D) z₀ :=
      (((rmExtNullForm ep j.1).2 z₀ hz₀).differentiableAt (isOpen_halfSpaceSet.mem_nhds hz₀)).pow D
    refine (h1.mul h2).differentiableWithinAt.congr_of_eventuallyEq (nhdsWithin_le_nhds ?_) ?_
    · filter_upwards [(isOpen_V_chart ep j.1).mem_nhds hz₀j] with z hz
      rw [anFun_val_eq_chart ep hD s j hz, Pi.mul_apply, extendZero_apply_of_mem _ hz]; rfl
    · rw [anFun_val_eq_chart ep hD s j hz₀j, Pi.mul_apply, extendZero_apply_of_mem _ hz₀j]; rfl⟩

lemma anFun_ℂ_eq_chart (ep : ExtParams P 𝔫 cl) {D : ℕ} (hD : 0 < D)
    (s : Γ((TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj, ⊤)) (j : ExtNonemptyIdx ep)
    {z : InfinitePlace F → ℂ} (hzj : z ∈ V_chart ep j.1) :
    (anFun_ℂ ep hD s).1 (fun p ↦ UpperHalfPlane.ofComplex (z p)) =
      (evChart_ext ep j (extractRatio_ℂ ep D j s)).eval hzj *
        (rmExtNullForm ep j.1).1 (fun p ↦ UpperHalfPlane.ofComplex (z p)) ^ D :=
  anFun_val_eq_chart ep hD s j hzj

lemma anFun_ℂ_add (ep : ExtParams P 𝔫 cl) {D : ℕ} (hD : 0 < D)
    (s₁ s₂ : Γ((TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj, ⊤)) :
    anFun_ℂ ep hD (s₁ + s₂) = anFun_ℂ ep hD s₁ + anFun_ℂ ep hD s₂ := by
  ext τ; obtain ⟨j, hzj⟩ := V_chart_cover_halfSpace ep (fun p ↦ (τ p).im_pos)
  have hτ : (fun p ↦ UpperHalfPlane.ofComplex (τ p : ℂ)) = τ :=
    funext fun p ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ p).im_pos
  have h12 := anFun_ℂ_eq_chart ep hD (s₁ + s₂) j hzj
  have h1 := anFun_ℂ_eq_chart ep hD s₁ j hzj; have h2 := anFun_ℂ_eq_chart ep hD s₂ j hzj
  rw [hτ] at h12 h1 h2
  change (anFun_ℂ ep hD (s₁ + s₂)).1 τ = (anFun_ℂ ep hD s₁).1 τ + (anFun_ℂ ep hD s₂).1 τ
  rw [h12, h1, h2, extractRatio_ℂ_add ep hD, map_add, HolomorphicOnOpen.eval_add, add_mul]

lemma anFun_ℂ_smul (ep : ExtParams P 𝔫 cl) {D : ℕ} (hD : 0 < D) (c : ℂ)
    (s : Γ((TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj, ⊤)) :
    letI : (Y0ℂ (C_ext_O ep)).Over (Spec (.of ℂ)) := ⟨sY0ℂ ep⟩
    letI : Module ℂ Γ((TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj, ⊤) :=
      Scheme.Modules.sectionsBaseModule ℂ _ ⊤
    anFun_ℂ ep hD (c • s) = c • anFun_ℂ ep hD s := by
  let : (Y0ℂ (C_ext_O ep)).Over (Spec (.of ℂ)) := ⟨sY0ℂ ep⟩
  let := Scheme.Modules.sectionsBaseModule ℂ (TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj ⊤
  ext τ; obtain ⟨j, hzj⟩ := V_chart_cover_halfSpace ep (fun p ↦ (τ p).im_pos)
  have hτ : (fun p ↦ UpperHalfPlane.ofComplex (τ p : ℂ)) = τ :=
    funext fun p ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ p).im_pos
  have hcs := anFun_ℂ_eq_chart ep hD (c • s) j hzj; have hs := anFun_ℂ_eq_chart ep hD s j hzj
  rw [hτ] at hcs hs
  change (anFun_ℂ ep hD (c • s)).1 τ = c * (anFun_ℂ ep hD s).1 τ
  let _ := y0CAlgebra ep (W_ℂ ep j.1)
  rw [hcs, hs, extractRatio_ℂ_smul ep hD j c s, map_mul, (evChart_ext ep j).commutes,
    HolomorphicOnOpen.eval_mul]
  change (c * _) * _ = _; ring

private lemma eval_V_O_eq_eval₂ (ep : ExtParams P 𝔫 cl) (j : ExtIndex ep)
    (Q : MvPolynomial (ExtIndex ep) (O_ext ep)) {z : InfinitePlace F → ℂ} (hz : z ∈ V_chart ep j) :
    ofSection (letI := ep.instFiniteExt; Classical.choose (Classical.choose_spec
        ((isProjEmbedding_rmExtBundle (C_ext_O ep)).exists_affine_chart j)) Q) (.of ℂ)
        ((C_ext_O ep).point (fun p ↦ UpperHalfPlane.ofComplex (z p))).left =
      MvPolynomial.eval₂ (ιO_ext ep) (fun k ↦ (rmExtNullForm ep k).1 (fun p ↦
        UpperHalfPlane.ofComplex (z p)) * ((rmExtNullForm ep j).1 (fun p ↦
          UpperHalfPlane.ofComplex (z p)))⁻¹) Q := by
  let _ := ep.instFiniteExt
  have hπ_j := Classical.choose_spec (Classical.choose_spec
    ((isProjEmbedding_rmExtBundle (C_ext_O ep)).exists_affine_chart j))
  have hτz_lands := ptC_of_V_chart_landsIn ep j hz
  rw [V_ℂ, landsIn_preimage, ptC_of_V_chart_fst] at hτz_lands
  have hcoords : (rmExtBundle (C_ext_O ep)).IsHomogeneousCoords
      ((C_ext_O ep).point (fun p ↦ UpperHalfPlane.ofComplex (z p))).left
      (rmExtNullCoords ep (fun p ↦ UpperHalfPlane.ofComplex (z p))) := by
    dsimp only [rmExtBundle]
    rw [New.LineBundle.IsHomogeneousCoords.pull_iff, ← Over.comp_left, (C_ext_O ep).point_comp_proj]
    exact rmExtNullCoordPoint_isHomogeneousCoords ep (ιO_ext ep) _
  have hbase : CommRingCat.Hom.hom (Spec.preimage
      (((C_ext_O ep).point (fun p ↦ UpperHalfPlane.ofComplex (z p))).left ≫
        (C_ext_O ep).scheme.hom)) = ιO_ext ep := by
    rw [Over.w]; change CommRingCat.Hom.hom (Spec.preimage (Spec.map (CommRingCat.ofHom _))) = _
    rw [Spec.preimage_map]; rfl
  rw [hπ_j.2.2 hτz_lands Q, hbase, show (fun k ↦ (rmExtBundle (C_ext_O ep)).transition j k (.of ℂ)
      ((C_ext_O ep).point (fun p ↦ UpperHalfPlane.ofComplex (z p))).left) =
      fun k ↦ rmExtNullCoords ep (fun p ↦ UpperHalfPlane.ofComplex (z p)) k *
        (rmExtNullCoords ep (fun p ↦ UpperHalfPlane.ofComplex (z p)) j)⁻¹ from
    funext fun k ↦ by simpa only [Ring.inverse_eq_inv'] using hcoords.transition_eq_mul_inverse hz.2.isUnit k]
  rfl

private lemma z'_mem_V_chart_of_slash (ep : ExtParams P 𝔫 cl) {w₀ : ℤ} {γ : GL (Fin 2) F}
    {c : ℂ} (hc : c ≠ 0)
    (h_sl : ∀ (a : ExtIndex ep) (τ : HilbertHalfSpace F),
      slash w₀ γ (rmExtNullForm ep a).1 τ = c * (rmExtNullForm ep a).1 τ)
    (j : ExtIndex ep) {z : InfinitePlace F → ℂ} (hz : z ∈ V_chart ep j) :
    (fun w ↦ ((γ • (fun u ↦ UpperHalfPlane.ofComplex (z u))) w : ℂ)) ∈ V_chart ep j := by
  let τ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
  let z' : InfinitePlace F → ℂ := fun w ↦ ((γ • τ) w : ℂ)
  have hτ' : (fun w ↦ UpperHalfPlane.ofComplex (z' w)) = γ • τ :=
    funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos ((γ • τ) w).im_pos
  have hj_nz : (rmExtNullForm ep j).1 (γ • τ) ≠ 0 := fun h0 ↦ by
    have h := h_sl j τ; rw [slash, h0, mul_zero] at h
    exact mul_ne_zero hc hz.2 h.symm
  exact ⟨fun w ↦ ((γ • τ) w).im_pos, by rwa [hτ']⟩

private lemma evC_ext_slash_eq_of_const (ep : ExtParams P 𝔫 cl) {w₀ : ℤ} {γ : GL (Fin 2) F}
    {c : ℂ} (hc : c ≠ 0)
    (h_sl : ∀ (a : ExtIndex ep) (τ : HilbertHalfSpace F),
      slash w₀ γ (rmExtNullForm ep a).1 τ = c * (rmExtNullForm ep a).1 τ)
    (j : ExtIndex ep) (p : Γ(C_ext_ℂ ep, V_ℂ ep j)) {z : InfinitePlace F → ℂ} (hz : z ∈ V_chart ep j)
    (hz' : (fun w ↦ ((γ • (fun u ↦ UpperHalfPlane.ofComplex (z u))) w : ℂ)) ∈ V_chart ep j) :
    (evC_ext ep j p).eval hz' = (evC_ext ep j p).eval hz := by
  let τ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
  let z' : InfinitePlace F → ℂ := fun w ↦ ((γ • τ) w : ℂ)
  have hτ' : (fun w ↦ UpperHalfPlane.ofComplex (z' w)) = γ • τ :=
    funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos ((γ • τ) w).im_pos
  have haf := automorphyFactor_ne_zero_of_gl w₀ γ τ
  have hratio_eq (k : ExtIndex ep) :
      (rmExtNullForm ep k).1 (γ • τ) * ((rmExtNullForm ep j).1 (γ • τ))⁻¹ =
        (rmExtNullForm ep k).1 τ * ((rmExtNullForm ep j).1 τ)⁻¹ := by
    have hk := h_sl k τ; have hj := h_sl j τ
    dsimp only [slash] at hk hj
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, ← mul_div_mul_left _ _ haf, hk, hj,
      mul_div_mul_left _ _ hc]
  have ha_eq (a : Γ((C_ext_O ep).scheme.left, V_O ep j)) :
      ofSection a (.of ℂ) ((C_ext_O ep).point (γ • τ)).left =
        ofSection a (.of ℂ) ((C_ext_O ep).point τ).left := by
    let _ := ep.instFiniteExt
    have hch := Classical.choose_spec ((isProjEmbedding_rmExtBundle (C_ext_O ep)).exists_affine_chart j)
    obtain ⟨Q, hQ⟩ := (Classical.choose_spec hch).1 a
    have h1 := eval_V_O_eq_eval₂ ep j Q hz; have h2 := eval_V_O_eq_eval₂ ep j Q hz'
    rw [hτ'] at h2; rw [← hQ, h2, h1]
    exact congr_arg (fun f ↦ MvPolynomial.eval₂ (ιO_ext ep) f Q) (funext hratio_eq)
  let _ := openAlgebraO (C_ext_O ep).scheme.hom (V_O ep j)
  let _ := bcOpenAlgebraO (C_ext_O ep).scheme.hom ℂ (V_ℂ ep j)
  let eA := pullbackTensorEquivOfIsAffineOpen (s := (C_ext_O ep).scheme.hom) (R' := ℂ)
    (isAffineOpen_V_O ep j)
  have h_tens (x : Γ((C_ext_O ep).scheme.left, V_O ep j) ⊗[O_ext ep] ℂ) :
      (evC_ext ep j (eA x)).eval hz' = (evC_ext ep j (eA x)).eval hz := by
    induction x using TensorProduct.inductionOn with
    | tmul a r =>
      have ht (u : InfinitePlace F → ℂ) (hu : u ∈ V_chart ep j) :
          (evC_ext ep j (eA (a ⊗ₜ[O_ext ep] r))).eval hu =
            r * ofSection a (.of ℂ) ((C_ext_O ep).point (fun w ↦ UpperHalfPlane.ofComplex (u w))).left := by
        change (evC_ext ep j (pullbackTensorHom _ ℂ (V_O ep j) (a ⊗ₜ r))).eval hu = _
        rw [pullbackTensorHom_tmul, map_mul (evC_ext ep j), HolomorphicOnOpen.eval_mul]
        have hr_ev : (evC_ext ep j (toOpenR' (C_ext_O ep).scheme.hom ℂ (V_ℂ ep j) r)).eval hu = r := by
          have hs : toOpenR' (C_ext_O ep).scheme.hom ℂ (V_ℂ ep j) r =
              (sC_extℂ ep).appLE ⊤ (V_ℂ ep j) le_top ((Scheme.ΓSpecIso (.of ℂ)).inv r) := rfl
          change ofSection (toOpenR' _ ℂ _ r) (.of ℂ) (ptC_of_V_chart ep u) = r
          rw [hs, ofSection_appLE (sC_extℂ ep) le_top _ (ptC_of_V_chart_landsIn ep j hu),
            ptC_of_V_chart_snd, ← Spec.map_id, ofSection_ΓSpecIso_inv]; simp
        rw [hr_ev, evC_ext_eval_app ep j a hu, mul_comm]
      rw [ht z' hz', ht z hz, hτ', ha_eq a]
    | add x y hx hy =>
      have h1 : (evC_ext ep j) (eA x + eA y) = (evC_ext ep j) (eA x) + (evC_ext ep j) (eA y) :=
        map_add (evC_ext ep j) _ _
      rw [map_add eA x y, h1, HolomorphicOnOpen.eval_add, HolomorphicOnOpen.eval_add, hx, hy]
  simpa only [eA.apply_symm_apply] using h_tens (eA.symm p)

private lemma automorphyFactor_natCast_mul (n : ℕ) (w : ℤ) (γ : GL (Fin 2) F)
    (τ : HilbertHalfSpace F) :
    automorphyFactor ((n : ℤ) * w) γ τ = automorphyFactor w γ τ ^ n := by
  induction n with
  | zero => simp [automorphyFactor, detNormFactor]
  | succ n ih =>
    have hadd := congr_fun (slash_add_weight ((n : ℤ) * w) w γ (fun _ ↦ (1 : ℂ)) (fun _ ↦ 1)) τ
    simp only [slash, mul_one] at hadd
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, hadd, ih, pow_succ]

private lemma anFun_ℂ_slash_eq_of_const (ep : ExtParams P 𝔫 cl) {D : ℕ} (hD : 0 < D)
    {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) {c : ℂ} (hc : c ≠ 0)
    (h_sl : ∀ (a : ExtIndex ep) (τ : HilbertHalfSpace F),
      slash (((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ)) γ (rmExtNullForm ep a).1 τ =
        c * (rmExtNullForm ep a).1 τ)
    (s : Γ((TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj, ⊤)) :
    slash (((D * (2 * 2 ^ Module.finrank ℚ F) : ℕ) : ℤ)) γ (anFun_ℂ ep hD s).1 =
      fun τ ↦ c ^ D * (anFun_ℂ ep hD s).1 τ := by
  let w0 : ℤ := ((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ)
  let lhsR : HolomorphicHalfSpaceRing F := ⟨slash (((D * (2 * 2 ^ Module.finrank ℚ F) : ℕ) : ℤ))
    γ (anFun_ℂ ep hD s).1, (anFun_ℂ ep hD s).2.slash _ hγ⟩
  let diff : HolomorphicHalfSpaceRing F := lhsR - c ^ D • anFun_ℂ ep hD s
  suffices h0 : diff = 0 by
    ext τ
    exact sub_eq_zero.mp (congrArg (fun g : HolomorphicHalfSpaceRing F ↦ g.1 τ) h0)
  let j₀ : ExtNonemptyIdx ep := ⟨Sum.inl (Sum.inl 0), W_ℂ_zero_nonempty ep⟩
  obtain ⟨z₀, hz₀⟩ := V_chart_zero_nonempty ep
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp ((isOpen_V_chart ep j₀.1).mem_nhds hz₀)
  by_contra hdiff_ne
  obtain ⟨z, hz_ball, hz_ne⟩ := halfSpaceSet_restrict_ne_zero hdiff_ne hr
    fun u hu ↦ (hr_sub hu).1
  let r_s := extractRatio_ℂ ep D j₀ s
  have : AlgebraicGeometry.IsIntegral (Y0ℂ (C_ext_O ep)) := isIntegral_Y0ℂ_ext ep
  have : IsDomain Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j₀.1) := have := j₀.2
    ((Y0ℂ (C_ext_O ep)).germToFunctionField_injective (W_ℂ ep j₀.1)).isDomain _
  let _ := ((ν0ℂ ep).appLE (V_ℂ ep j₀.1) (W_ℂ ep j₀.1) (W_ℂ_eq_preimage_V_ℂ ep j₀.1).le).hom.toAlgebra
  obtain ⟨_, q, p, hq, hrel⟩ := exists_integral_and_denom_W_ℂ ep j₀ r_s
  let x_q : Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j₀.1) :=
    ((ν0ℂ ep).appLE (V_ℂ ep j₀.1) (W_ℂ ep j₀.1) (W_ℂ_eq_preimage_V_ℂ ep j₀.1).le).hom
      ((pC_extℂ ep).app (V_O ep j₀.1) q)
  have hx_q : x_q ≠ 0 := fun h0 ↦ by
    obtain ⟨z₁, _, _, hnz⟩ := holomorphic_nz_of_ne_zero_V_O ep j₀.1 q hq z₀ hz₀ 1 one_pos
    exact hnz (by rw [algebraMap_W_ℂ_injective ep j₀ (h0.trans (map_zero _).symm), map_zero]; rfl)
  have hdiff_cont : ContinuousAt
      (fun u : InfinitePlace F → ℂ ↦ diff.1 (fun w ↦ UpperHalfPlane.ofComplex (u w))) z :=
    ((diff.2 z (hr_sub hz_ball).1).differentiableAt
      (isOpen_halfSpaceSet.mem_nhds (hr_sub hz_ball).1)).continuousAt
  obtain ⟨ε, hε, hε_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Metric.isOpen_ball.mem_nhds hz_ball) (hdiff_cont.eventually_ne hz_ne))
  obtain ⟨z₁, hz₁_ε, hz₁_V, hxq_z₁⟩ := hevChart_loc_ext ep j₀ x_q hx_q z (hr_sub hz_ball) ε hε
  have hdiff_z₁_ne : diff.1 (fun w ↦ UpperHalfPlane.ofComplex (z₁ w)) ≠ 0 := (hε_sub hz₁_ε).2
  apply hdiff_z₁_ne
  let τ₁ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z₁ w)
  let z₁' : InfinitePlace F → ℂ := fun w ↦ ((γ • τ₁) w : ℂ)
  have hτ₁' : (fun w ↦ UpperHalfPlane.ofComplex (z₁' w)) = γ • τ₁ :=
    funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos ((γ • τ₁) w).im_pos
  have hz₁' : z₁' ∈ V_chart ep j₀.1 := z'_mem_V_chart_of_slash ep hc h_sl j₀.1 hz₁_V
  have hq_eq := evC_ext_slash_eq_of_const ep hc h_sl j₀.1 ((pC_extℂ ep).app (V_O ep j₀.1) q) hz₁_V hz₁'
  have hp_eq := evC_ext_slash_eq_of_const ep hc h_sl j₀.1 p hz₁_V hz₁'
  have hq_nz : (evC_ext ep j₀.1 ((pC_extℂ ep).app (V_O ep j₀.1) q)).eval hz₁_V ≠ 0 := by
    rwa [← evChart_ext_comp_ν0ℂ]
  have hrel' : ((ν0ℂ ep).appLE (V_ℂ ep j₀.1) (W_ℂ ep j₀.1)
      (W_ℂ_eq_preimage_V_ℂ ep j₀.1).le).hom ((pC_extℂ ep).app (V_O ep j₀.1) q) * r_s =
      ((ν0ℂ ep).appLE (V_ℂ ep j₀.1) (W_ℂ ep j₀.1)
      (W_ℂ_eq_preimage_V_ℂ ep j₀.1).le).hom p := hrel
  have hrel_eval := congrArg (evChart_ext ep j₀) hrel'
  have hr_eq : (evChart_ext ep j₀ r_s).eval hz₁' = (evChart_ext ep j₀ r_s).eval hz₁_V := by
    have h1 := congrArg (fun h : HolomorphicOnOpen F _ ↦ h.eval hz₁_V) hrel_eval
    have h2 := congrArg (fun h : HolomorphicOnOpen F _ ↦ h.eval hz₁') hrel_eval
    rw [map_mul, HolomorphicOnOpen.eval_mul, evChart_ext_comp_ν0ℂ, evChart_ext_comp_ν0ℂ] at h1 h2
    rw [hq_eq, hp_eq, ← h1] at h2; exact mul_left_cancel₀ hq_nz h2
  have han1 := anFun_ℂ_eq_chart ep hD s j₀ hz₁_V
  have han2 := anFun_ℂ_eq_chart ep hD s j₀ hz₁'
  rw [hτ₁'] at han2
  have hwt : (((D * (2 * 2 ^ Module.finrank ℚ F) : ℕ) : ℤ)) = (D : ℤ) * w0 := by
    dsimp only [w0]; push_cast; rfl
  have hdiff_val : diff.1 τ₁ = slash (((D * (2 * 2 ^ Module.finrank ℚ F) : ℕ) : ℤ))
      γ (anFun_ℂ ep hD s).1 τ₁ - c ^ D * (anFun_ℂ ep hD s).1 τ₁ := rfl
  change diff.1 τ₁ = 0
  rw [hdiff_val, slash, hwt, automorphyFactor_natCast_mul, han2, han1, hr_eq]
  have hj₀_sl := h_sl j₀.1 τ₁; dsimp only [slash] at hj₀_sl
  have hfac : automorphyFactor w0 γ τ₁ ^ D *
        ((evChart_ext ep j₀ r_s).eval hz₁_V * (rmExtNullForm ep j₀.1).1 (γ • τ₁) ^ D) =
      (evChart_ext ep j₀ r_s).eval hz₁_V *
        (automorphyFactor w0 γ τ₁ * (rmExtNullForm ep j₀.1).1 (γ • τ₁)) ^ D := by ring
  rw [hfac, hj₀_sl]; ring

theorem anFun_ℂ_mem_extTheta (hF : 2 ≤ Module.finrank ℚ F) (ep : ExtParams P 𝔫 cl)
    {D : ℕ} (hD : 0 < D) (s : Γ((TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj, ⊤)) :
    (anFun_ℂ ep hD s).1 ∈
      ClassicalSubgroupForms (extThetaLevelGroup ep) ((D * (2 * 2 ^ Module.finrank ℚ F) : ℕ) : ℤ) := by
  refine koecher_mem_classicalSubgroupForms_of_finiteIndex hF P cl (extThetaLevelGroup_le_one ep)
    (finiteIndex_extThetaLevelGroup_in_one ep) (anFun_ℂ ep hD s).2 fun γ hγ ↦ ?_
  have h := anFun_ℂ_slash_eq_of_const ep hD (extThetaLevelGroup_le_one ep hγ).1 (c := 1) one_ne_zero
    (fun a τ ↦ (congr_fun ((mem_classicalSubgroupForms_iff.mp (rmExtNullForm_mem hF ep a)).1 γ hγ) τ).trans
      (one_mul _).symm) s
  exact h.trans (funext fun _ ↦ by rw [one_pow, one_mul])

theorem anFun_ℂ_mem_Γ₀ (hF : 2 ≤ Module.finrank ℚ F) (ep : ExtParams P 𝔫 cl)
    (pkg : ExtSheetPackage ep) {d : ℕ} (hd : 0 < d)
    (s : Γ((TauCeti.tensorPow (L0ℂ (C_ext_O ep)) (extIndexInOne ep * d)).obj, ⊤)) :
    (anFun_ℂ ep (mul_pos (extIndexInOne_pos ep) hd) s).1 ∈ ClassicalSubgroupForms pkg.Γ₀
      (((extIndexInOne ep * d * (2 * 2 ^ Module.finrank ℚ F) : ℕ) : ℤ)) := by
  have : ((extThetaLevelGroup ep).subgroupOf (GammaPrincipal P 1 cl)).FiniteIndex :=
    finiteIndex_extThetaLevelGroup_in_one ep
  have hfi : (pkg.Γ₀.subgroupOf (GammaPrincipal P 1 cl)).FiniteIndex :=
    Subgroup.finiteIndex_of_le (H := (extThetaLevelGroup ep).subgroupOf (GammaPrincipal P 1 cl))
      fun _ h ↦ Subgroup.mem_subgroupOf.mpr (pkg.hΓ₁Γ₀ (Subgroup.mem_subgroupOf.mp h))
  refine koecher_mem_classicalSubgroupForms_of_finiteIndex hF P cl pkg.hΓ₀G hfi
    (anFun_ℂ ep (mul_pos (extIndexInOne_pos ep) hd) s).2 fun γ hγ ↦ ?_
  obtain ⟨c_γ, hc_pow, -, -, ha_sl⟩ := exists_slash_const_of_mem_Γ₀ hF ep pkg hγ
  have hc_ne : c_γ ≠ 0 := fun h0 ↦ by rw [h0, zero_pow (extIndexInOne_pos ep).ne'] at hc_pow; norm_num at hc_pow
  exact (anFun_ℂ_slash_eq_of_const ep (mul_pos (extIndexInOne_pos ep) hd)
    (pkg.hΓ₀G hγ).1 hc_ne ha_sl s).trans (funext fun _ ↦ by rw [pow_mul, hc_pow, one_pow, one_mul])

/-- Injective `ℂ`-linear analytification from `L0ℂ^{⊗ D}` sections into `ClassicalSubgroupForms`. -/
def an_ext_sub (hF : 2 ≤ Module.finrank ℚ F) (ep : ExtParams P 𝔫 cl) {D : ℕ} (hD : 0 < D) :
    letI : (Y0ℂ (C_ext_O ep)).Over (Spec (.of ℂ)) := ⟨sY0ℂ ep⟩
    letI : Module ℂ Γ((TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj, ⊤) :=
      Scheme.Modules.sectionsBaseModule ℂ (TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj ⊤
    Γ((TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj, ⊤) →ₗ[ℂ]
      ClassicalSubgroupForms (extThetaLevelGroup ep) ((D * (2 * 2 ^ Module.finrank ℚ F) : ℕ) : ℤ) :=
  letI : (Y0ℂ (C_ext_O ep)).Over (Spec (.of ℂ)) := ⟨sY0ℂ ep⟩
  letI : Module ℂ Γ((TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj, ⊤) :=
    Scheme.Modules.sectionsBaseModule ℂ (TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj ⊤
  { toFun := fun s ↦ ⟨(anFun_ℂ ep hD s).1, anFun_ℂ_mem_extTheta hF ep hD s⟩
    map_add' := fun s₁ s₂ ↦ Subtype.ext (congrArg (fun g : HolomorphicHalfSpaceRing F ↦ g.1) (anFun_ℂ_add ep hD s₁ s₂))
    map_smul' := fun c s ↦ Subtype.ext (congrArg (fun g : HolomorphicHalfSpaceRing F ↦ g.1) (anFun_ℂ_smul ep hD c s)) }

theorem an_ext_sub_injective (hF : 2 ≤ Module.finrank ℚ F) (ep : ExtParams P 𝔫 cl)
    {D : ℕ} (hD : 0 < D) : Function.Injective (an_ext_sub hF ep hD) := by
  intro s₁ s₂ h_eq
  let j₀ : ExtNonemptyIdx ep := ⟨Sum.inl (Sum.inl 0), W_ℂ_zero_nonempty ep⟩
  have hrat : extractRatio_ℂ ep D j₀ s₁ = extractRatio_ℂ ep D j₀ s₂ := by
    apply evChart_ext_injective ep j₀; ext z hz
    have hv := congr_fun (congrArg Subtype.val h_eq) (fun p ↦ UpperHalfPlane.ofComplex (z p))
    change (anFun_ℂ ep hD s₁).1 _ = (anFun_ℂ ep hD s₂).1 _ at hv
    rw [anFun_ℂ_eq_chart ep hD s₁ j₀ hz, anFun_ℂ_eq_chart ep hD s₂ j₀ hz] at hv
    exact mul_right_cancel₀ (pow_ne_zero D hz.2) hv
  have := isIntegral_Y0ℂ_ext ep; have := j₀.2
  exact InvertibleSheaf.map_injective_of_isIntegral (TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D)
    (homOfLE le_top : W_ℂ ep j₀.1 ⟶ ⊤)
    (by rw [extractRatio_ℂ_spec ep D j₀ s₁, extractRatio_ℂ_spec ep D j₀ s₂, hrat])

/-- Injective `ℂ`-linear analytification for `pkg.Γ₀`. -/
def an_ext (hF : 2 ≤ Module.finrank ℚ F) (ep : ExtParams P 𝔫 cl) (pkg : ExtSheetPackage ep)
    {d : ℕ} (hd : 0 < d) :
    letI : (Y0ℂ (C_ext_O ep)).Over (Spec (.of ℂ)) := ⟨sY0ℂ ep⟩
    letI : Module ℂ Γ((TauCeti.tensorPow (L0ℂ (C_ext_O ep)) (extIndexInOne ep * d)).obj, ⊤) :=
      Scheme.Modules.sectionsBaseModule ℂ (TauCeti.tensorPow (L0ℂ (C_ext_O ep)) (extIndexInOne ep * d)).obj ⊤
    Γ((TauCeti.tensorPow (L0ℂ (C_ext_O ep)) (extIndexInOne ep * d)).obj, ⊤) →ₗ[ℂ]
      ClassicalSubgroupForms pkg.Γ₀ (((extIndexInOne ep * d * (2 * 2 ^ Module.finrank ℚ F) : ℕ) : ℤ)) :=
  letI : (Y0ℂ (C_ext_O ep)).Over (Spec (.of ℂ)) := ⟨sY0ℂ ep⟩
  letI : Module ℂ Γ((TauCeti.tensorPow (L0ℂ (C_ext_O ep)) (extIndexInOne ep * d)).obj, ⊤) :=
    Scheme.Modules.sectionsBaseModule ℂ (TauCeti.tensorPow (L0ℂ (C_ext_O ep)) (extIndexInOne ep * d)).obj ⊤
  { toFun := fun s ↦ ⟨(anFun_ℂ ep (mul_pos (extIndexInOne_pos ep) hd) s).1, anFun_ℂ_mem_Γ₀ hF ep pkg hd s⟩
    map_add' := fun s₁ s₂ ↦ Subtype.ext (congrArg (fun g : HolomorphicHalfSpaceRing F ↦ g.1) (anFun_ℂ_add ep (mul_pos (extIndexInOne_pos ep) hd) s₁ s₂))
    map_smul' := fun c s ↦ Subtype.ext (congrArg (fun g : HolomorphicHalfSpaceRing F ↦ g.1) (anFun_ℂ_smul ep (mul_pos (extIndexInOne_pos ep) hd) c s)) }
theorem an_ext_injective (hF : 2 ≤ Module.finrank ℚ F) (ep : ExtParams P 𝔫 cl)
    (pkg : ExtSheetPackage ep) {d : ℕ} (hd : 0 < d) :
    Function.Injective (an_ext hF ep pkg hd) := by
  intro s₁ s₂ h
  have h1 : (anFun_ℂ ep (mul_pos (extIndexInOne_pos ep) hd) s₁).1 =
      (anFun_ℂ ep (mul_pos (extIndexInOne_pos ep) hd) s₂).1 :=
    congrArg (fun g : ClassicalSubgroupForms pkg.Γ₀
      (((extIndexInOne ep * d * (2 * 2 ^ Module.finrank ℚ F) : ℕ) : ℤ)) ↦ g.1) h
  exact an_ext_sub_injective hF ep (mul_pos (extIndexInOne_pos ep) hd) (Subtype.ext h1)

end AnalyticEvaluation

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
