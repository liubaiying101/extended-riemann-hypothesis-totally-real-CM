module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtChartSetup
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ChartDensity
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.OpenHolomorphic
import Lib.HilbertModularForms.Geometry.Engine.RMThetaHolomorphic
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Holomorphic Evaluation on `C_ext_ℂ` (`ExtChartEval`)

1. `evC_ext`: `ℂ`-algebra homomorphism `Γ(C_ext_ℂ ep, V_ℂ ep j) →ₐ[ℂ] HolomorphicOnOpen F (V_chart ep j)`.
2. `evC_ext_eval_app`: compatibility of `evC_ext` with `(C_ext_O ep).point`.
3. `holomorphic_nz_of_ne_zero_V_O`: for nonzero `q : Γ(C_ext_O ep, V_O ep j)`,
   `evC_ext ep j (pC_extℂ.app q)` does not vanish identically near any `z₀ ∈ V_chart ep j`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter Limits NumberField NumberField.InfinitePlace
  Opposite TauCeti TauCeti.AlgebraicGeometry TopologicalSpace
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame New New.PointFn
open scoped Classical nonZeroDivisors NumberField TensorProduct Topology

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section EvalC

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

attribute [local instance] extOAlgebraℂ

lemma rmExtCoords_analyticAt' (ep : ExtParams P 𝔫 cl) (j : ExtIndex ep)
    {τ₀ : InfinitePlace F → ℂ} (hτ₀ : τ₀ ∈ halfSpaceSet F) :
    AnalyticAt ℂ (fun τ : InfinitePlace F → ℂ ↦
      rmExtNullCoords ep (fun w ↦ UpperHalfPlane.ofComplex (τ w)) j) τ₀ := by
  have hAbAn (n : ℕ) (hn : n ≠ 0) (a b : F) : AnalyticAt ℂ
      (fun τ : InfinitePlace F → ℂ ↦
        rmThetaAb ep.e n a b (fun w ↦ UpperHalfPlane.ofComplex (τ w))) τ₀ := by
    have han := rmClassicalTheta_periodMap_analyticAt_tau ep.he.2.1 hn 1 a ![0, b] hτ₀
    exact han.congr (Filter.Eventually.of_forall fun τ ↦ by
      dsimp only [rmThetaAb]; congr 1; ext w; simp [rmPeriodMap])
  rcases j with (s | ⟨⟩) | s | p
  · refine ((rmLevelThetaCoord_levelLift_scaled_analyticAt_tau (P.t cl) ep.he one_ne_zero
      (ep.r' * ep.r' * 1) 0 s hτ₀).pow (4 * 2 ^ Module.finrank ℚ F)).congr
        (Filter.Eventually.of_forall fun τ ↦ ?_)
    have hg : rmGaussFactor ep.e (ep.r' * ep.r') (fun w ↦ UpperHalfPlane.ofComplex (τ w)) 0 = 1 := by
      simp [rmGaussFactor]
    simp [rmExtNullCoords, rmAugNullCoords, rmLevelLift_zero, hg]
  · exact analyticAt_rmAugE0 (P.t cl) ep.he odd_one ep.hr' hτ₀
  · exact (hAbAn 4 (by norm_num) (rmLevelU0 (P.t cl) ep.e (extEvenLevel F 𝔫) s)
      (rmLevelU1 (P.t cl) ep.e (extEvenLevel F 𝔫) s)).pow _
  · exact (hAbAn 1 one_ne_zero (rmLevelAbChar0 (P.t cl) ep.e 1 ep.r ep.i p.1)
      (rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i p.1)).mul
      ((hAbAn 1 one_ne_zero (rmLevelAbChar0 (P.t cl) ep.e 1 ep.r ep.i p.2)
        (rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i p.2)).pow _)

private lemma ofSection_ptC_of_V_O_eq_eval₂ (ep : ExtParams P 𝔫 cl) (j : ExtIndex ep)
    (Q : MvPolynomial (ExtIndex ep) (O_ext ep)) {z : InfinitePlace F → ℂ} (hz : z ∈ V_chart ep j) :
    ofSection (letI := ep.instFiniteExt; Classical.choose (Classical.choose_spec
        ((isProjEmbedding_rmExtBundle (C_ext_O ep)).exists_affine_chart j)) Q) (.of ℂ)
        ((C_ext_O ep).point (fun p ↦ UpperHalfPlane.ofComplex (z p))).left =
      MvPolynomial.eval₂ (ιO_ext ep) (fun k ↦ (rmExtNullForm ep k).1 (fun p ↦
        UpperHalfPlane.ofComplex (z p)) * ((rmExtNullForm ep j).1 (fun p ↦
          UpperHalfPlane.ofComplex (z p)))⁻¹) Q := by
  have : Finite (ExtIndex ep) := ep.instFiniteExt
  have hπ_j := Classical.choose_spec (Classical.choose_spec
    ((isProjEmbedding_rmExtBundle (C_ext_O ep)).exists_affine_chart j))
  have hτz_lands := ptC_of_V_chart_landsIn ep j hz
  rw [V_ℂ, landsIn_preimage, ptC_of_V_chart_fst] at hτz_lands
  have hev := hπ_j.2.2 hτz_lands Q
  have hcoords : (rmExtBundle (C_ext_O ep)).IsHomogeneousCoords
      ((C_ext_O ep).point (fun p ↦ UpperHalfPlane.ofComplex (z p))).left
      (rmExtNullCoords ep (fun p ↦ UpperHalfPlane.ofComplex (z p))) := by
    dsimp only [rmExtBundle]
    rw [New.LineBundle.IsHomogeneousCoords.pull_iff, ← Over.comp_left, (C_ext_O ep).point_comp_proj]
    exact rmExtNullCoordPoint_isHomogeneousCoords ep (ιO_ext ep) _
  have hu : IsUnit (rmExtNullCoords ep (fun p ↦ UpperHalfPlane.ofComplex (z p)) j) := hz.2.isUnit
  have hbase : CommRingCat.Hom.hom (Spec.preimage
      (((C_ext_O ep).point (fun p ↦ UpperHalfPlane.ofComplex (z p))).left ≫
        (C_ext_O ep).scheme.hom)) = ιO_ext ep := by
    rw [Over.w]; change CommRingCat.Hom.hom (Spec.preimage (Spec.map (CommRingCat.ofHom _))) = _
    rw [Spec.preimage_map]; rfl
  have htr : (fun k ↦ (rmExtBundle (C_ext_O ep)).transition j k (.of ℂ)
      ((C_ext_O ep).point (fun p ↦ UpperHalfPlane.ofComplex (z p))).left) =
      fun k ↦ rmExtNullCoords ep (fun p ↦ UpperHalfPlane.ofComplex (z p)) k *
        (rmExtNullCoords ep (fun p ↦ UpperHalfPlane.ofComplex (z p)) j)⁻¹ :=
    funext fun k ↦ by simpa only [Ring.inverse_eq_inv'] using hcoords.transition_eq_mul_inverse hu k
  rw [hev, hbase, htr]; rfl

private lemma ofSection_ptC_of_V_O_analytic (ep : ExtParams P 𝔫 cl) (j : ExtIndex ep)
    (a : Γ((C_ext_O ep).scheme.left, V_O ep j)) {z₀ : InfinitePlace F → ℂ} (hz₀ : z₀ ∈ V_chart ep j) :
    AnalyticAt ℂ (fun z ↦ ofSection a (.of ℂ)
      ((C_ext_O ep).point (fun p ↦ UpperHalfPlane.ofComplex (z p))).left) z₀ := by
  have : Finite (ExtIndex ep) := ep.instFiniteExt
  have hch := Classical.choose_spec ((isProjEmbedding_rmExtBundle (C_ext_O ep)).exists_affine_chart j)
  obtain ⟨Q, rfl⟩ := (Classical.choose_spec hch).1 a
  have han_ratio (k : ExtIndex ep) :
      AnalyticAt ℂ (fun z ↦ (rmExtNullForm ep k).1 (fun p ↦ UpperHalfPlane.ofComplex (z p)) *
        ((rmExtNullForm ep j).1 (fun p ↦ UpperHalfPlane.ofComplex (z p)))⁻¹) z₀ :=
    (rmExtCoords_analyticAt' ep k hz₀.1).mul ((rmExtCoords_analyticAt' ep j hz₀.1).inv hz₀.2)
  have han_sum : AnalyticAt ℂ (∑ m ∈ Q.support, (fun z ↦ ιO_ext ep (Q.coeff m)) *
      ∏ k ∈ m.support, (fun z ↦ ((rmExtNullForm ep k).1 (fun p ↦ UpperHalfPlane.ofComplex (z p)) *
        ((rmExtNullForm ep j).1 (fun p ↦ UpperHalfPlane.ofComplex (z p)))⁻¹) ^ m k)) z₀ :=
    Finset.analyticAt_sum Q.support fun m _ ↦
      analyticAt_const.mul (Finset.analyticAt_prod m.support fun k _ ↦ (han_ratio k).pow (m k))
  refine han_sum.congr ?_
  filter_upwards [(isOpen_V_chart ep j).mem_nhds hz₀] with z hz
  simp only [Finset.sum_apply, Pi.mul_apply, Finset.prod_apply]
  rw [← MvPolynomial.eval₂_eq, ← ofSection_ptC_of_V_O_eq_eval₂ ep j Q hz]

lemma evC_ext_analyticAt (ep : ExtParams P 𝔫 cl) (j : ExtIndex ep)
    (s : Γ(C_ext_ℂ ep, V_ℂ ep j)) {z₀ : InfinitePlace F → ℂ} (hz₀ : z₀ ∈ V_chart ep j) :
    AnalyticAt ℂ (fun z ↦ ofSection s (.of ℂ) (ptC_of_V_chart ep z)) z₀ := by
  let _ := openAlgebraO (C_ext_O ep).scheme.hom (V_O ep j)
  let _ := bcOpenAlgebraO (C_ext_O ep).scheme.hom ℂ (V_ℂ ep j)
  let e_tens := pullbackTensorEquivOfIsAffineOpen (s := (C_ext_O ep).scheme.hom) (R' := ℂ)
    (isAffineOpen_V_O ep j)
  let s_tens := e_tens.symm s
  have hs_an : AnalyticAt ℂ (fun z ↦ ofSection (e_tens s_tens) (.of ℂ) (ptC_of_V_chart ep z)) z₀ := by
    induction s_tens using TensorProduct.inductionOn with
    | tmul a c =>
      have h_eq : ∀ z ∈ V_chart ep j,
          ofSection (e_tens (a ⊗ₜ[O_ext ep] c)) (.of ℂ) (ptC_of_V_chart ep z) =
            c * ofSection a (.of ℂ)
              ((C_ext_O ep).point (fun p ↦ UpperHalfPlane.ofComplex (z p))).left := fun z hz ↦ by
        change ofSection (pullbackTensorHom (C_ext_O ep).scheme.hom ℂ (V_O ep j) (a ⊗ₜ c))
          (.of ℂ) (ptC_of_V_chart ep z) = _
        have hl := ptC_of_V_chart_landsIn ep j hz
        have hl' : LandsIn (ptC_of_V_chart ep z) (pC_extℂ ep ⁻¹ᵁ V_O ep j) := hl
        have hev1 : ofSection ((pC_extℂ ep).app (V_O ep j) a) (.of ℂ) (ptC_of_V_chart ep z) =
            ofSection a (.of ℂ) ((C_ext_O ep).point (fun p ↦ UpperHalfPlane.ofComplex (z p))).left := by
          rw [Scheme.Hom.app_eq_appLE (pC_extℂ ep), ← ptC_of_V_chart_fst ep z]
          exact PointFn.ofSection_appLE (pC_extℂ ep) le_rfl a hl'
        have hev2 : ofSection (toOpenR' (C_ext_O ep).scheme.hom ℂ (V_ℂ ep j) c) (.of ℂ)
            (ptC_of_V_chart ep z) = c := by
          have hs : toOpenR' (C_ext_O ep).scheme.hom ℂ (V_ℂ ep j) c =
              (sC_extℂ ep).appLE ⊤ (V_ℂ ep j) le_top ((Scheme.ΓSpecIso (.of ℂ)).inv c) := rfl
          rw [hs, ofSection_appLE (sC_extℂ ep) le_top _ hl, ptC_of_V_chart_snd, ← Spec.map_id,
            ofSection_ΓSpecIso_inv]; simp
        rw [pullbackTensorHom_tmul, ofSection_eq hl, map_mul,
          ← ofSection_eq hl, ← ofSection_eq hl, hev1, hev2, mul_comm]
      refine ((analyticAt_const (v := c)).mul (ofSection_ptC_of_V_O_analytic ep j a hz₀)).congr ?_
      filter_upwards [(isOpen_V_chart ep j).mem_nhds hz₀] with z hz; exact (h_eq z hz).symm
    | add x y hx hy =>
      rw [map_add]
      refine (hx.add hy).congr ?_
      filter_upwards [(isOpen_V_chart ep j).mem_nhds hz₀] with z hz
      dsimp only [Pi.add_apply]
      rw [ofSection_eq (ptC_of_V_chart_landsIn ep j hz), ofSection_eq (ptC_of_V_chart_landsIn ep j hz),
        ofSection_eq (ptC_of_V_chart_landsIn ep j hz), map_add]
  simpa [s_tens] using hs_an

/-- Holomorphic evaluation of sections `Γ(C_ext_ℂ ep, V_ℂ ep j)` on `V_chart ep j`. -/
def evC_ext (ep : ExtParams P 𝔫 cl) (j : ExtIndex ep) :
    letI := cExtCAlgebra ep (V_ℂ ep j)
    Γ(C_ext_ℂ ep, V_ℂ ep j) →ₐ[ℂ] HolomorphicOnOpen F (V_chart ep j) :=
  letI := cExtCAlgebra ep (V_ℂ ep j)
  { toFun := fun s ↦ ⟨fun z ↦ ofSection s (.of ℂ) (ptC_of_V_chart ep z.1), fun z₀ hz₀ ↦ by
      have heq : ∀ᶠ z in 𝓝 z₀, extendZero F (V_chart ep j)
          (fun u ↦ ofSection s (.of ℂ) (ptC_of_V_chart ep u.1)) z =
          ofSection s (.of ℂ) (ptC_of_V_chart ep z) := by
        filter_upwards [(isOpen_V_chart ep j).mem_nhds hz₀] with z hz
        exact extendZero_apply_of_mem _ hz
      exact ((evC_ext_analyticAt ep j s hz₀).congr (Filter.EventuallyEq.symm heq)).differentiableAt.differentiableWithinAt⟩
    map_one' := by
      ext z hz; change ofSection (1 : Γ(C_ext_ℂ ep, V_ℂ ep j)) (.of ℂ) (ptC_of_V_chart ep z) = 1
      rw [ofSection_eq (ptC_of_V_chart_landsIn ep j hz), map_one]
    map_mul' a b := by
      ext z hz; change ofSection (a * b) (.of ℂ) (ptC_of_V_chart ep z) =
        ofSection a (.of ℂ) (ptC_of_V_chart ep z) * ofSection b (.of ℂ) (ptC_of_V_chart ep z)
      rw [ofSection_eq (ptC_of_V_chart_landsIn ep j hz), ofSection_eq (ptC_of_V_chart_landsIn ep j hz),
        ofSection_eq (ptC_of_V_chart_landsIn ep j hz), map_mul]
    map_zero' := by
      ext z hz; change ofSection (0 : Γ(C_ext_ℂ ep, V_ℂ ep j)) (.of ℂ) (ptC_of_V_chart ep z) = 0
      rw [ofSection_eq (ptC_of_V_chart_landsIn ep j hz), map_zero]
    map_add' a b := by
      ext z hz; change ofSection (a + b) (.of ℂ) (ptC_of_V_chart ep z) =
        ofSection a (.of ℂ) (ptC_of_V_chart ep z) + ofSection b (.of ℂ) (ptC_of_V_chart ep z)
      rw [ofSection_eq (ptC_of_V_chart_landsIn ep j hz), ofSection_eq (ptC_of_V_chart_landsIn ep j hz),
        ofSection_eq (ptC_of_V_chart_landsIn ep j hz), map_add]
    commutes' c := by
      ext z hz
      have hs : toOpenR' (C_ext_O ep).scheme.hom ℂ (V_ℂ ep j) c =
          (sC_extℂ ep).appLE ⊤ (V_ℂ ep j) le_top ((Scheme.ΓSpecIso (.of ℂ)).inv c) := rfl
      change ofSection (toOpenR' (C_ext_O ep).scheme.hom ℂ (V_ℂ ep j) c) (.of ℂ) (ptC_of_V_chart ep z) = c
      rw [hs, ofSection_appLE (sC_extℂ ep) le_top _ (ptC_of_V_chart_landsIn ep j hz),
        ptC_of_V_chart_snd, ← Spec.map_id, ofSection_ΓSpecIso_inv]; simp }

lemma evC_ext_eval_app (ep : ExtParams P 𝔫 cl) (j : ExtIndex ep)
    (a : Γ((C_ext_O ep).scheme.left, V_O ep j)) {z : InfinitePlace F → ℂ} (hz : z ∈ V_chart ep j) :
    (evC_ext ep j ((pC_extℂ ep).app (V_O ep j) a)).eval hz =
      ofSection a (.of ℂ) ((C_ext_O ep).point (fun p ↦ UpperHalfPlane.ofComplex (z p))).left := by
  have hl : LandsIn (ptC_of_V_chart ep z) (pC_extℂ ep ⁻¹ᵁ V_O ep j) := ptC_of_V_chart_landsIn ep j hz
  change ofSection ((pC_extℂ ep).app (V_O ep j) a) (.of ℂ) (ptC_of_V_chart ep z) = _
  rw [Scheme.Hom.app_eq_appLE (pC_extℂ ep), ← ptC_of_V_chart_fst ep z]
  exact PointFn.ofSection_appLE (pC_extℂ ep) le_rfl a hl

lemma holomorphic_nz_of_ne_zero_V_O (ep : ExtParams P 𝔫 cl) (j : ExtIndex ep)
    (q : Γ((C_ext_O ep).scheme.left, V_O ep j)) (hq : q ≠ 0) :
    ∀ z₀ ∈ V_chart ep j, ∀ ε > 0, ∃ z₁ ∈ Metric.ball z₀ ε, ∃ hz₁ : z₁ ∈ V_chart ep j,
      (evC_ext ep j ((pC_extℂ ep).app (V_O ep j) q)).eval hz₁ ≠ 0 := by
  have : Finite (ExtIndex ep) := ep.instFiniteExt
  have hch := Classical.choose_spec ((isProjEmbedding_rmExtBundle (C_ext_O ep)).exists_affine_chart j)
  obtain ⟨Q, rfl⟩ := (Classical.choose_spec hch).1 q
  let G : HolomorphicHalfSpaceRing F := ∑ m ∈ Q.support,
    (ιO_ext ep (Q.coeff m)) • (rmExtNullForm ep j ^ (Q.totalDegree - m.sum fun _ k ↦ k) *
      ∏ k ∈ m.support, rmExtNullForm ep k ^ m k)
  have hG_eq (τ : HilbertHalfSpace F) (hτj : (rmExtNullForm ep j).1 τ ≠ 0) :
      G.1 τ = (rmExtNullForm ep j).1 τ ^ Q.totalDegree *
        ofSection (Classical.choose hch Q) (.of ℂ) ((C_ext_O ep).point τ).left := by
    have hzτ : (fun p ↦ (τ p : ℂ)) ∈ V_chart ep j := ⟨fun p ↦ (τ p).im_pos, by
      simpa only [UpperHalfPlane.ofComplex_apply_of_im_pos (τ _).im_pos] using hτj⟩
    have hτ_eq : (fun p ↦ UpperHalfPlane.ofComplex ((τ p : ℂ))) = τ :=
      funext fun p ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ p).im_pos
    have hev := ofSection_ptC_of_V_O_eq_eval₂ ep j Q hzτ
    rw [hτ_eq] at hev; rw [hev, MvPolynomial.eval₂_eq, Finset.mul_sum]
    have hG_lhs : G.1 τ = ∑ m ∈ Q.support, ιO_ext ep (Q.coeff m) * ((rmExtNullForm ep j).1 τ ^
        (Q.totalDegree - m.sum fun _ k ↦ k) * ∏ k ∈ m.support, (rmExtNullForm ep k).1 τ ^ m k) := by
      dsimp only [G]; simp
    rw [hG_lhs]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hpow : (rmExtNullForm ep j).1 τ ^ Q.totalDegree =
        (rmExtNullForm ep j).1 τ ^ (Q.totalDegree - m.sum fun _ k ↦ k) *
          ∏ k ∈ m.support, (rmExtNullForm ep j).1 τ ^ m k := by
      rw [Finset.prod_pow_eq_pow_sum, ← pow_add]; congr 1
      exact (Nat.sub_add_cancel (MvPolynomial.le_totalDegree hm)).symm
    have hinv : (∏ k ∈ m.support, (rmExtNullForm ep j).1 τ ^ m k) *
        (∏ k ∈ m.support, ((rmExtNullForm ep k).1 τ * ((rmExtNullForm ep j).1 τ)⁻¹) ^ m k) =
        ∏ k ∈ m.support, (rmExtNullForm ep k).1 τ ^ m k := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [← mul_pow, mul_left_comm, mul_inv_cancel₀ hτj, mul_one]
    rw [hpow]; linear_combination -ιO_ext ep (Q.coeff m) *
      (rmExtNullForm ep j).1 τ ^ (Q.totalDegree - m.sum fun _ k ↦ k) * hinv
  have hG_ne : G ≠ 0 := by
    intro hG0; apply hq
    have h_fs (s : Γ((C_ext_O ep).scheme.left, V_O ep j)) :
        ofSection s Γ((C_ext_O ep).scheme.left, V_O ep j) (isAffineOpen_V_O ep j).fromSpec = s := by
      have h := ofSection_map_fromSpec (isAffineOpen_V_O ep j) s (𝟙 _)
      simpa [Spec.map_id] using h
    have hzero := (C_ext_O ep).isSeparatingFamily.pointFn_ext
      (isRegularOn_ofSection (Classical.choose hch Q))
      (isRegularOn_ofSection (0 : Γ((C_ext_O ep).scheme.left, V_O ep j))) (fun τ hlands ↦ ?_)
      _ (isAffineOpen_V_O ep j).fromSpec (landsIn_fromSpec (isAffineOpen_V_O ep j) (𝟙 _))
    · rwa [h_fs, h_fs] at hzero
    · have hcoords : (rmExtBundle (C_ext_O ep)).IsHomogeneousCoords
          ((C_ext_O ep).point τ).left (rmExtNullCoords ep τ) := by
        dsimp only [rmExtBundle]
        rw [New.LineBundle.IsHomogeneousCoords.pull_iff, ← Over.comp_left, (C_ext_O ep).point_comp_proj]
        exact rmExtNullCoordPoint_isHomogeneousCoords ep (ιO_ext ep) τ
      have hu := (hcoords.landsIn_iff_isUnit j).mp hlands
      have h0 := congrArg (fun f : HolomorphicHalfSpaceRing F ↦ f.1 τ) hG0
      rw [hG_eq τ hu.ne_zero] at h0
      have hval : ofSection (Classical.choose hch Q) (.of ℂ) ((C_ext_O ep).point τ).left = 0 :=
        mul_left_cancel₀ (pow_ne_zero _ hu.ne_zero) (h0.trans (mul_zero _).symm)
      rw [hval, ofSection_eq hlands, map_zero]
  intro z₀ hz₀ ε hε
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.mem_nhds_iff.mp ((isOpen_V_chart ep j).mem_nhds hz₀)
  obtain ⟨z₁, hz₁_ball, hGz₁⟩ := halfSpaceSet_restrict_ne_zero hG_ne (lt_min hε hr₀)
    fun z hz ↦ (hr₀_sub (Metric.ball_subset_ball (min_le_right ε r₀) hz)).1
  have hz₁ : z₁ ∈ V_chart ep j := hr₀_sub (Metric.ball_subset_ball (min_le_right ε r₀) hz₁_ball)
  refine ⟨z₁, Metric.ball_subset_ball (min_le_left ε r₀) hz₁_ball, hz₁, ?_⟩
  rw [evC_ext_eval_app]; intro h0; apply hGz₁; rw [hG_eq _ hz₁.2, h0, mul_zero]

end EvalC

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
