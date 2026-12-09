module

public import Lib.HilbertModularForms.Silliman.Rationality.ComplexSheetSurjectivity
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtChartExtend
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtChartInj
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtChartOverlap
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtCuspEscape
import Lib.HilbertModularForms.Silliman.Rationality.AugCuspSheets
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtChartNorm
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtY0Integrality
import Lib.HilbertModularForms.Silliman.Rationality.RatioStabilizer
import Lib.Speed
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Ring

/-!
# Chart Ratio Algebra & Sheet Lifting for Divisor Witnesses (`ExtDivisorSetup`)

1. `extChartPullbackAlgHom`, `evChart_ext_injective`, `evC_ext_injective`.
2. `extRatioC` / `extRatioA`: projective ratio generators of `Γ(C_ext_ℂ ep, V_ℂ ep j.1)`,
   with `adjoin_extRatioC_eq_top`.
3. `extTheta_smul_eval`: `extThetaLevelGroup ep`-invariance of `evChart_ext` on `V_chart ep j.1`.
4. `exists_good_section_of_sheetPackage`: nonzero `g_good ∈ Γ(Y0ℂ, W_ℂ ep j.1)` such that any
   `χ : Γ(Y0ℂ, W_ℂ ep j.1) →ₐ[ℂ] ℂ` with `χ g_good ≠ 0` is evaluation at a point of `V_chart`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter NumberField NumberField.InfinitePlace
  TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame New New.PointFn
open scoped Classical nonZeroDivisors NumberField Polynomial TensorProduct

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section DivisorSetup

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

attribute [local instance] extOAlgebraℂ

/-- `ℂ`-algebra pullback map `Γ(C_ext_ℂ ep, V_ℂ ep j.1) →ₐ[ℂ] Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1)`. -/
def extChartPullbackAlgHom (ep : ExtParams P 𝔫 cl) (j : ExtNonemptyIdx ep) :
    letI := cExtCAlgebra ep (V_ℂ ep j.1)
    letI := y0CAlgebra ep (W_ℂ ep j.1)
    Γ(C_ext_ℂ ep, V_ℂ ep j.1) →ₐ[ℂ] Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1) :=
  letI := cExtCAlgebra ep (V_ℂ ep j.1)
  letI := y0CAlgebra ep (W_ℂ ep j.1)
  { toRingHom := ((ν0ℂ ep).appLE (V_ℂ ep j.1) (W_ℂ ep j.1) (W_ℂ_eq_preimage_V_ℂ ep j.1).le).hom
    commutes' c := by
      have hR := (Scheme.Hom.appLE_comp_appLE (ν0ℂ ep) (sC_extℂ ep) ⊤ (V_ℂ ep j.1) (W_ℂ ep j.1)
        (le_top : V_ℂ ep j.1 ≤ sC_extℂ ep ⁻¹ᵁ ⊤) (W_ℂ_eq_preimage_V_ℂ ep j.1).le).trans
        (by rw [ν0ℂ_snd ep])
      change ((ν0ℂ ep).appLE _ _ _).hom (((sC_extℂ ep).appLE ⊤ (V_ℂ ep j.1)
        (le_top : V_ℂ ep j.1 ≤ sC_extℂ ep ⁻¹ᵁ ⊤)).hom ((Scheme.ΓSpecIso (.of ℂ)).inv c)) =
        ((sY0ℂ ep).appLE ⊤ (W_ℂ ep j.1) (le_top : W_ℂ ep j.1 ≤ sY0ℂ ep ⁻¹ᵁ ⊤)).hom _
      rw [← CommRingCat.comp_apply, hR]; rfl }

lemma extChartPullbackAlgHom_injective (ep : ExtParams P 𝔫 cl) (j : ExtNonemptyIdx ep) :
    Function.Injective (extChartPullbackAlgHom ep j) :=
  algebraMap_W_ℂ_injective ep j

lemma evChart_ext_injective (ep : ExtParams P 𝔫 cl) (j : ExtNonemptyIdx ep) :
    Function.Injective (evChart_ext ep j) := by
  let _ := y0CAlgebra ep (W_ℂ ep j.1)
  rw [injective_iff_map_eq_zero]
  intro a ha; by_contra ha0
  obtain ⟨z₀, hz₀⟩ := nonEmpty_V_chart_of_nonempty_W_ℂ ep j.1 j.2
  obtain ⟨z₁, _, hz₁, hnz⟩ := hevChart_loc_ext ep j a ha0 z₀ hz₀ 1 one_pos
  exact hnz (by rw [ha]; rfl)

lemma evC_ext_injective (ep : ExtParams P 𝔫 cl) (j : ExtNonemptyIdx ep) :
    Function.Injective (evC_ext ep j.1) := fun a b hab ↦
  extChartPullbackAlgHom_injective ep j <| evChart_ext_injective ep j <| by
    change evChart_ext ep j (((ν0ℂ ep).appLE (V_ℂ ep j.1) (W_ℂ ep j.1)
      (W_ℂ_eq_preimage_V_ℂ ep j.1).le).hom a) = evChart_ext ep j (((ν0ℂ ep).appLE (V_ℂ ep j.1)
      (W_ℂ ep j.1) (W_ℂ_eq_preimage_V_ℂ ep j.1).le).hom b)
    rw [evChart_ext_comp_ν0ℂ, evChart_ext_comp_ν0ℂ, hab]

/-- Complex evaluation `ℂ`-algebra hom on `HolomorphicOnOpen F V` at `z ∈ V`. -/
def openHolEvalAlgHom {V : Set (InfinitePlace F → ℂ)} {z : InfinitePlace F → ℂ} (hz : z ∈ V) :
    HolomorphicOnOpen F V →ₐ[ℂ] ℂ where
  toFun f := f.eval hz
  map_one' := HolomorphicOnOpen.eval_one hz
  map_mul' f g := HolomorphicOnOpen.eval_mul f g hz
  map_zero' := HolomorphicOnOpen.eval_zero hz
  map_add' f g := HolomorphicOnOpen.eval_add f g hz
  commutes' _ := rfl

private lemma ofSection_ptC_of_V_O_eq_eval₂' (ep : ExtParams P 𝔫 cl) (j : ExtIndex ep)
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
  have htr : (fun k ↦ (rmExtBundle (C_ext_O ep)).transition j k (.of ℂ)
      ((C_ext_O ep).point (fun p ↦ UpperHalfPlane.ofComplex (z p))).left) =
      fun k ↦ rmExtNullCoords ep (fun p ↦ UpperHalfPlane.ofComplex (z p)) k *
        (rmExtNullCoords ep (fun p ↦ UpperHalfPlane.ofComplex (z p)) j)⁻¹ :=
    funext fun k ↦ by simpa only [Ring.inverse_eq_inv'] using hcoords.transition_eq_mul_inverse hz.2.isUnit k
  rw [hπ_j.2.2 hτz_lands Q, hbase, htr]; rfl

/-- Projective coordinate ratio generator `h_a / h_j` in `Γ(C_ext_ℂ ep, V_ℂ ep j.1)`. -/
def extRatioC (ep : ExtParams P 𝔫 cl) (j : ExtNonemptyIdx ep) (a : ExtIndex ep) :
    Γ(C_ext_ℂ ep, V_ℂ ep j.1) :=
  let _ := ep.instFiniteExt
  let π_j := Classical.choose (Classical.choose_spec
    ((isProjEmbedding_rmExtBundle (C_ext_O ep)).exists_affine_chart j.1))
  (pC_extℂ ep).app (V_O ep j.1) (π_j (MvPolynomial.X a))

/-- Image of `extRatioC` inside `Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1)`. -/
def extRatioA (ep : ExtParams P 𝔫 cl) (j : ExtNonemptyIdx ep) (a : ExtIndex ep) :
    Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1) :=
  extChartPullbackAlgHom ep j (extRatioC ep j a)

lemma extRatioC_eval (ep : ExtParams P 𝔫 cl) (j : ExtNonemptyIdx ep) (a : ExtIndex ep)
    {z : InfinitePlace F → ℂ} (hz : z ∈ V_chart ep j.1) :
    (evC_ext ep j.1 (extRatioC ep j a)).eval hz =
      (rmExtNullForm ep a).1 (fun p ↦ UpperHalfPlane.ofComplex (z p)) /
        (rmExtNullForm ep j.1).1 (fun p ↦ UpperHalfPlane.ofComplex (z p)) := by
  have : Finite (ExtIndex ep) := ep.instFiniteExt
  rw [extRatioC, evC_ext_eval_app ep j.1 _ hz, ofSection_ptC_of_V_O_eq_eval₂' ep j.1 _ hz]
  simp [MvPolynomial.eval₂_X, div_eq_mul_inv]

lemma extRatioA_eval (ep : ExtParams P 𝔫 cl) (j : ExtNonemptyIdx ep) (a : ExtIndex ep)
    {z : InfinitePlace F → ℂ} (hz : z ∈ V_chart ep j.1) :
    (evChart_ext ep j (extRatioA ep j a)).eval hz =
      (rmExtNullForm ep a).1 (fun p ↦ UpperHalfPlane.ofComplex (z p)) /
        (rmExtNullForm ep j.1).1 (fun p ↦ UpperHalfPlane.ofComplex (z p)) := by
  rw [extRatioA]; change (evChart_ext ep j (((ν0ℂ ep).appLE _ _ _).hom _)).eval hz = _
  rw [evChart_ext_comp_ν0ℂ]; exact extRatioC_eval ep j a hz

lemma extRatioC_self (ep : ExtParams P 𝔫 cl) (j : ExtNonemptyIdx ep) :
    extRatioC ep j j.1 = 1 := evC_ext_injective ep j <| by
  ext z hz; rw [map_one, HolomorphicOnOpen.eval_one, extRatioC_eval ep j j.1 hz, div_self hz.2]

lemma adjoin_extRatioC_eq_top (ep : ExtParams P 𝔫 cl) (j : ExtNonemptyIdx ep) :
    letI := cExtCAlgebra ep (V_ℂ ep j.1)
    Algebra.adjoin ℂ (Set.range (extRatioC ep j)) = ⊤ := by
  let _ := cExtCAlgebra ep (V_ℂ ep j.1)
  let _ := openAlgebraO (C_ext_O ep).scheme.hom (V_O ep j.1)
  let _ := bcOpenAlgebraO (C_ext_O ep).scheme.hom ℂ (V_ℂ ep j.1)
  let eA := pullbackTensorEquivOfIsAffineOpen (s := (C_ext_O ep).scheme.hom) (R' := ℂ)
    (isAffineOpen_V_O ep j.1)
  have : Finite (ExtIndex ep) := ep.instFiniteExt
  let hch := Classical.choose_spec ((isProjEmbedding_rmExtBundle (C_ext_O ep)).exists_affine_chart j.1)
  let π_j := Classical.choose hch; have hπ_j := Classical.choose_spec hch
  rw [eq_top_iff]; intro s _
  rw [← eA.apply_symm_apply s]; induction eA.symm s using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
  | tmul a c =>
    have hc_eq : eA (a ⊗ₜ[O_ext ep] c) =
        algebraMap ℂ Γ(C_ext_ℂ ep, V_ℂ ep j.1) c * ((pC_extℂ ep).app (V_O ep j.1)).hom a := by
      change pullbackTensorHom (C_ext_O ep).scheme.hom ℂ (V_O ep j.1) (a ⊗ₜ c) = _
      rw [pullbackTensorHom_tmul, mul_comm]; rfl
    rw [hc_eq]; refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) ?_
    obtain ⟨Q, rfl⟩ := hπ_j.1 a
    clear hc_eq
    induction Q using MvPolynomial.induction_on with
    | C r =>
      have hO : ((pC_extℂ ep).app (V_O ep j.1)).hom (π_j (MvPolynomial.C r)) =
          algebraMap ℂ Γ(C_ext_ℂ ep, V_ℂ ep j.1) (ιO_ext ep r) := evC_ext_injective ep j <| by
        ext z hz
        rw [evC_ext_eval_app ep j.1 _ hz, ofSection_ptC_of_V_O_eq_eval₂' ep j.1 _ hz,
          MvPolynomial.eval₂_C]
        exact (congrArg (fun f : HolomorphicOnOpen F _ ↦ f.eval hz)
          ((evC_ext ep j.1).commutes (ιO_ext ep r))).symm
      rw [hO]; exact Subalgebra.algebraMap_mem _ _
    | add p q hp hq => rw [map_add, map_add]; exact Subalgebra.add_mem _ hp hq
    | mul_X p i hp =>
      rw [map_mul, map_mul]; exact Subalgebra.mul_mem _ hp (Algebra.subset_adjoin ⟨i, rfl⟩)

lemma extTheta_smul_eval (hF : 2 ≤ Module.finrank ℚ F) (ep : ExtParams P 𝔫 cl)
    (j : ExtNonemptyIdx ep) {γ : GL (Fin 2) F} (hγ : γ ∈ extThetaLevelGroup ep)
    {z : InfinitePlace F → ℂ} (hz : z ∈ V_chart ep j.1) :
    let τ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
    let z' : InfinitePlace F → ℂ := fun w ↦ ((γ • τ) w : ℂ)
    ∃ hz' : z' ∈ V_chart ep j.1, ∀ u : Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1),
      (evChart_ext ep j u).eval hz' = (evChart_ext ep j u).eval hz := by
  intro τ z'
  let w0 : ℤ := ((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ)
  have hslash (a : ExtIndex ep) (τ₀ : HilbertHalfSpace F) : (rmExtNullForm ep a).1 (γ • τ₀) =
      (automorphyFactor w0 γ τ₀)⁻¹ * (rmExtNullForm ep a).1 τ₀ := by
    have hinv := congrFun ((mem_classicalSubgroupForms_iff.mp (rmExtNullForm_mem hF ep a)).1 γ hγ) τ₀
    change automorphyFactor w0 γ τ₀ * (rmExtNullForm ep a).1 (γ • τ₀) = (rmExtNullForm ep a).1 τ₀ at hinv
    exact eq_inv_mul_iff_mul_eq₀ (automorphyFactor_ne_zero_of_gl w0 γ τ₀) |>.mpr hinv
  have hV_inv : ∀ (w : InfinitePlace F → ℂ) (hw : w ∈ V_chart ep j.1),
      (fun p ↦ ((γ • fun r ↦ UpperHalfPlane.ofComplex (w r)) p : ℂ)) ∈ V_chart ep j.1 := fun w hw ↦ by
    let τ_w : HilbertHalfSpace F := fun r ↦ UpperHalfPlane.ofComplex (w r)
    have hτ_w : (fun p ↦ UpperHalfPlane.ofComplex (((γ • τ_w) p : ℂ))) = γ • τ_w :=
      funext fun p ↦ UpperHalfPlane.ofComplex_apply_of_im_pos ((γ • τ_w) p).im_pos
    exact ⟨fun p ↦ ((γ • τ_w) p).im_pos, by
      rw [hτ_w, hslash j.1 τ_w]; exact mul_ne_zero (inv_ne_zero (automorphyFactor_ne_zero_of_gl w0 γ τ_w)) hw.2⟩
  have hC_all : ∀ (w : InfinitePlace F → ℂ) (hw : w ∈ V_chart ep j.1)
      (c : Γ(C_ext_ℂ ep, V_ℂ ep j.1)),
      (evChart_ext ep j (extChartPullbackAlgHom ep j c)).eval (hV_inv w hw) =
        (evChart_ext ep j (extChartPullbackAlgHom ep j c)).eval hw := fun w hw c ↦ by
    let _ := cExtCAlgebra ep (V_ℂ ep j.1); let _ := y0CAlgebra ep (W_ℂ ep j.1)
    let τ_w : HilbertHalfSpace F := fun r ↦ UpperHalfPlane.ofComplex (w r)
    have hτ_w : (fun p ↦ UpperHalfPlane.ofComplex (((γ • τ_w) p : ℂ))) = γ • τ_w :=
      funext fun p ↦ UpperHalfPlane.ofComplex_apply_of_im_pos ((γ • τ_w) p).im_pos
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ (adjoin_extRatioC_eq_top ep j ▸ Algebra.mem_top :
        c ∈ Algebra.adjoin ℂ (Set.range (extRatioC ep j)))
    · rintro _ ⟨a, rfl⟩
      change (evChart_ext ep j (extRatioA ep j a)).eval (hV_inv w hw) =
        (evChart_ext ep j (extRatioA ep j a)).eval hw
      rw [extRatioA_eval ep j a (hV_inv w hw), extRatioA_eval ep j a hw, hτ_w, hslash a, hslash j.1]
      exact mul_div_mul_left _ _ (inv_ne_zero (automorphyFactor_ne_zero_of_gl w0 γ τ_w))
    · intro α; simp only [AlgHom.commutes]; rfl
    · intro x y _ _ hx hy; rw [map_add, map_add, HolomorphicOnOpen.eval_add, HolomorphicOnOpen.eval_add, hx, hy]
    · intro x y _ _ hx hy; rw [map_mul, map_mul, HolomorphicOnOpen.eval_mul, HolomorphicOnOpen.eval_mul, hx, hy]
  refine ⟨hV_inv z hz, fun u ↦ ?_⟩
  have : AlgebraicGeometry.IsIntegral (Y0ℂ (C_ext_O ep)) := isIntegral_Y0ℂ_ext ep
  have : IsDomain Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1) := have := j.2
    ((Y0ℂ (C_ext_O ep)).germToFunctionField_injective (W_ℂ ep j.1)).isDomain _
  let _ := ((ν0ℂ ep).appLE (V_ℂ ep j.1) (W_ℂ ep j.1) (W_ℂ_eq_preimage_V_ℂ ep j.1).le).hom.toAlgebra
  obtain ⟨_, q, p, hq, hrel⟩ := exists_integral_and_denom_W_ℂ ep j u
  let φ_ν := extChartPullbackAlgHom ep j; let q_C := (pC_extℂ ep).app (V_O ep j.1) q
  by_contra hne
  have hof_cont : ContinuousOn (fun w : InfinitePlace F → ℂ ↦
      (fun r ↦ UpperHalfPlane.ofComplex (w r) : HilbertHalfSpace F)) (halfSpaceSet F) :=
    continuousOn_pi.mpr fun r ↦ UpperHalfPlane.isOpenEmbedding_coe.isInducing.continuousOn_iff.mpr <|
      (continuous_apply r).continuousOn.congr fun w hw ↦
        congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (hw r))
  have hz'_cont : ContinuousAt (fun w : InfinitePlace F → ℂ ↦
      (fun p ↦ ((γ • fun r ↦ UpperHalfPlane.ofComplex (w r)) p : ℂ))) z :=
    continuousAt_pi.mpr fun p ↦ UpperHalfPlane.continuous_coe.continuousAt.comp <|
      (continuous_const_smul (toGLReal p γ)).continuousAt.comp <|
      (continuous_apply p).continuousAt.comp ((hof_cont z hz.1).continuousAt (isOpen_halfSpaceSet.mem_nhds hz.1))
  have hdiff_cont : ContinuousAt (fun w : InfinitePlace F → ℂ ↦
      extendZero F (V_chart ep j.1) (evChart_ext ep j u).1
        (fun p ↦ ((γ • fun r ↦ UpperHalfPlane.ofComplex (w r)) p : ℂ)) -
      extendZero F (V_chart ep j.1) (evChart_ext ep j u).1 w) z :=
    (((evChart_ext ep j u).2.continuousOn.continuousAt
      ((isOpen_V_chart ep j.1).mem_nhds (hV_inv z hz))).comp hz'_cont).sub
      ((evChart_ext ep j u).2.continuousOn.continuousAt ((isOpen_V_chart ep j.1).mem_nhds hz))
  have hdiff_ne : extendZero F (V_chart ep j.1) (evChart_ext ep j u).1 z' -
      extendZero F (V_chart ep j.1) (evChart_ext ep j u).1 z ≠ 0 := by
    rw [extendZero_apply_of_mem _ (hV_inv z hz), extendZero_apply_of_mem _ hz]; exact sub_ne_zero.mpr hne
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem ((isOpen_V_chart ep j.1).mem_nhds hz) (hdiff_cont.eventually_ne hdiff_ne))
  obtain ⟨z₁, hz₁_ball, hz₁_v, hq_z₁⟩ := holomorphic_nz_of_ne_zero_V_O ep j.1 q hq z hz r hr
  have hq_z₁' : (evChart_ext ep j (φ_ν q_C)).eval (hV_inv z₁ hz₁_v) ≠ 0 := by
    rw [hC_all z₁ hz₁_v q_C]; change (evChart_ext ep j (((ν0ℂ ep).appLE _ _ _).hom q_C)).eval hz₁_v ≠ 0
    rw [evChart_ext_comp_ν0ℂ]; exact hq_z₁
  have hrel_eval {z_pt : InfinitePlace F → ℂ} (hz_pt : z_pt ∈ V_chart ep j.1) :
      (evChart_ext ep j (φ_ν q_C)).eval hz_pt * (evChart_ext ep j u).eval hz_pt =
        (evChart_ext ep j (φ_ν p)).eval hz_pt := by
    change φ_ν q_C * u = φ_ν p at hrel
    simpa only [map_mul, HolomorphicOnOpen.eval_mul] using
      congrArg (fun f : HolomorphicOnOpen F _ ↦ f.eval hz_pt) (congrArg (evChart_ext ep j) hrel)
  have heq₁ : (evChart_ext ep j u).eval (hV_inv z₁ hz₁_v) = (evChart_ext ep j u).eval hz₁_v := by
    apply mul_left_cancel₀ hq_z₁'; rw [hrel_eval (hV_inv z₁ hz₁_v), hC_all z₁ hz₁_v p, hC_all z₁ hz₁_v q_C]
    exact (hrel_eval hz₁_v).symm
  have hbad := (hr_sub hz₁_ball).2
  rw [Set.mem_ofPred_eq, extendZero_apply_of_mem _ (hV_inv z₁ hz₁_v), extendZero_apply_of_mem _ hz₁_v] at hbad
  exact hbad (sub_eq_zero.mpr heq₁)

/-- Pullback of `pkg.f₀ / h_j` to `Γ(C_ext_ℂ ep, V_ℂ ep j.1)`. -/
def extF0C (ep : ExtParams P 𝔫 cl) (j : ExtNonemptyIdx ep) (pkg : ExtSheetPackage ep) :
    Γ(C_ext_ℂ ep, V_ℂ ep j.1) :=
  let _ := cExtCAlgebra ep (V_ℂ ep j.1)
  let _ := ep.instFiniteAug
  let _ := Fintype.ofFinite (RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1))
  ∑ a, pkg.Λ' 0 a • extRatioC ep j (Sum.inl a)

/-- Pullback of `pkg.f_basis k / h_j` to `Γ(C_ext_ℂ ep, V_ℂ ep j.1)`. -/
def extFkC (ep : ExtParams P 𝔫 cl) (j : ExtNonemptyIdx ep) (pkg : ExtSheetPackage ep)
    (k : Fin (Fintype.card (InfinitePlace F))) : Γ(C_ext_ℂ ep, V_ℂ ep j.1) :=
  let _ := cExtCAlgebra ep (V_ℂ ep j.1)
  let _ := ep.instFiniteAug
  let _ := Fintype.ofFinite (RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1))
  ∑ a, pkg.Λ' k.succ a • extRatioC ep j (Sum.inl a)

/-- Homogenization of `Q : MvPolynomial (Fin g) ℂ` in `extF0C` and `extFkC`. -/
def homPolyC (ep : ExtParams P 𝔫 cl) (j : ExtNonemptyIdx ep) (pkg : ExtSheetPackage ep)
    (Q : MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ) : Γ(C_ext_ℂ ep, V_ℂ ep j.1) :=
  let _ := cExtCAlgebra ep (V_ℂ ep j.1)
  ∑ m ∈ Q.support, Q.coeff m • (extF0C ep j pkg ^ (Q.totalDegree - m.sum fun _ k ↦ k) *
    ∏ k ∈ m.support, extFkC ep j pkg k ^ m k)

private lemma extLinSum_eval (ep : ExtParams P 𝔫 cl) (j : ExtNonemptyIdx ep)
    (c : (RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1) ⊕ Unit) → ℂ)
    {z : InfinitePlace F → ℂ} (hz : z ∈ V_chart ep j.1) :
    let _ := cExtCAlgebra ep (V_ℂ ep j.1); let _ := ep.instFiniteAug
    let _ := Fintype.ofFinite (RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1))
    (evC_ext ep j.1 (∑ a, c a • extRatioC ep j (Sum.inl a))).eval hz =
      (∑ a, c a • rmAugNullForm P cl ep.he odd_one ep.hr' a).1
        (fun w ↦ UpperHalfPlane.ofComplex (z w)) /
        (rmExtNullForm ep j.1).1 (fun w ↦ UpperHalfPlane.ofComplex (z w)) := by
  let _ := cExtCAlgebra ep (V_ℂ ep j.1); let _ := ep.instFiniteAug
  let _ := Fintype.ofFinite (RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1))
  have hext (a) : rmExtNullForm ep (Sum.inl a) = rmAugNullForm P cl ep.he odd_one ep.hr' a := rfl
  let ev := (openHolEvalAlgHom hz).comp (evC_ext ep j.1)
  change ev (∑ a, c a • extRatioC ep j (Sum.inl a)) = _
  rw [map_sum, holomorphic_sum_smul_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_smul, smul_eq_mul]; change c a * (evC_ext ep j.1 (extRatioC ep j (Sum.inl a))).eval hz = _
  rw [extRatioC_eval ep j (Sum.inl a) hz, hext]; ring

lemma extF0C_eval (ep : ExtParams P 𝔫 cl) (j : ExtNonemptyIdx ep) (pkg : ExtSheetPackage ep)
    {z : InfinitePlace F → ℂ} (hz : z ∈ V_chart ep j.1) :
    (evC_ext ep j.1 (extF0C ep j pkg)).eval hz =
      pkg.f₀.1 (fun w ↦ UpperHalfPlane.ofComplex (z w)) /
        (rmExtNullForm ep j.1).1 (fun w ↦ UpperHalfPlane.ofComplex (z w)) := by
  rw [extF0C, extLinSum_eval ep j (pkg.Λ' 0) hz, ← pkg.hf₀_eq]

lemma extFkC_eval (ep : ExtParams P 𝔫 cl) (j : ExtNonemptyIdx ep) (pkg : ExtSheetPackage ep)
    (k : Fin (Fintype.card (InfinitePlace F))) {z : InfinitePlace F → ℂ} (hz : z ∈ V_chart ep j.1) :
    (evC_ext ep j.1 (extFkC ep j pkg k)).eval hz =
      (pkg.f_basis k).1 (fun w ↦ UpperHalfPlane.ofComplex (z w)) /
        (rmExtNullForm ep j.1).1 (fun w ↦ UpperHalfPlane.ofComplex (z w)) := by
  rw [extFkC, extLinSum_eval ep j (pkg.Λ' k.succ) hz, ← pkg.hf_eq k]

lemma homPolyC_eval (ep : ExtParams P 𝔫 cl) (j : ExtNonemptyIdx ep) (pkg : ExtSheetPackage ep)
    (Q : MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ)
    {z : InfinitePlace F → ℂ} (hz : z ∈ V_chart ep j.1)
    (hf0 : pkg.f₀.1 (fun w ↦ UpperHalfPlane.ofComplex (z w)) ≠ 0) :
    (evC_ext ep j.1 (homPolyC ep j pkg Q)).eval hz =
      ((evC_ext ep j.1 (extF0C ep j pkg)).eval hz) ^ Q.totalDegree *
        MvPolynomial.eval (fun k ↦ (pkg.f_basis k).1 (fun w ↦ UpperHalfPlane.ofComplex (z w)) /
          pkg.f₀.1 (fun w ↦ UpperHalfPlane.ofComplex (z w))) Q := by
  let _ := cExtCAlgebra ep (V_ℂ ep j.1); let τ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
  let ev := (openHolEvalAlgHom hz).comp (evC_ext ep j.1); change ev (homPolyC ep j pkg Q) = _
  rw [homPolyC, map_sum, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [map_smul, map_mul, map_pow, map_prod, smul_eq_mul]; simp_rw [map_pow]
  have hprod : (∏ k ∈ m.support, ev (extFkC ep j pkg k) ^ m k) =
      ev (extF0C ep j pkg) ^ (m.sum fun _ c ↦ c) *
        ∏ k ∈ m.support, ((pkg.f_basis k).1 τ / pkg.f₀.1 τ) ^ m k := by
    rw [Finsupp.sum_of_support_subset _ Finset.Subset.rfl _ (fun _ _ ↦ rfl),
      ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [← mul_pow]; change ((evC_ext ep j.1 (extFkC ep j pkg k)).eval hz) ^ _ =
      ((evC_ext ep j.1 (extF0C ep j pkg)).eval hz * _) ^ _
    rw [extF0C_eval ep j pkg hz, extFkC_eval ep j pkg k hz]
    change ((pkg.f_basis k).1 τ / (rmExtNullForm ep j.1).1 τ) ^ _ = _
    dsimp only [τ]; field_simp [hf0, hz.2]
  rw [hprod, ← mul_assoc (ev (extF0C ep j pkg) ^ _), ← pow_add,
    Nat.sub_add_cancel (MvPolynomial.le_totalDegree hm)]
  change Q.coeff m * (ev (extF0C ep j pkg) ^ Q.totalDegree * _) = ev (extF0C ep j pkg) ^ Q.totalDegree * _
  ring

end DivisorSetup

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
