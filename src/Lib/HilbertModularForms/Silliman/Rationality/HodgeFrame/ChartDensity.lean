module

public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.BallNonvanishing
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ComplexHodgeAnalytic
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ComplexHodgeFrame
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ShiftBundle
public import Lib.HilbertModularForms.Silliman.Rationality.SubgroupForms
public import TauCeti.AlgebraicGeometry.Modules.RationalEmbedding
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar
import TauCeti.Topology.Sheaves.Presheaf

/-!
# Chart Density, Polynomial Denominator Clearing, & Generic Rational Matching

1. `halfSpaceSet_restrict_ne_zero`: convexity of `halfSpaceSet F` + 1D analytic identity implies
   any nonzero `g : HolomorphicHalfSpaceRing F` is nonzero at some point of any ball in `ℍ^F`.
2. `exists_mem_ball_chartOpen_of_nonempty`: Zariski-dense uniformisation + `hev_loc` + affine
   `basicOpen` basis implies `chartOpen D (U j ⊓ W)` is dense in `chartOpen D (U j)`.
3. `mvpolyClearDen`, `pointEvalAlgHom`, `germToFFAlgHom`, `MatchesRat`,
   `matchesRat_of_hodgeSections`, `mvpoly_nonzero_on_halfSpace`, `mvpolyClearDen_eval_halfSpace`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsDedekindDomain Limits MonoidalCategory
  NumberField NumberField.InfinitePlace Opposite Polynomial TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli New New.PointFn
open scoped Classical nonZeroDivisors NumberField Polynomial Topology

namespace Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame

section HalfSpaceIdentity

private lemma convex_halfSpaceSet {F : Type} [Field F] [NumberField F] :
    Convex ℝ (halfSpaceSet F) := by
  intro a ha b hb s t hs ht hst p
  simp only [halfSpaceSet, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, Complex.real_smul,
    Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at *
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rw [zero_add] at hst; rw [hst, zero_mul, one_mul, zero_add]; exact hb p
  · exact add_pos_of_pos_of_nonneg (mul_pos hs_pos (ha p)) (mul_nonneg ht (hb p).le)

/-- Any nonzero global holomorphic function on `ℍ^F` does not vanish identically on any nonempty
open ball `Metric.ball z₀ r ⊆ halfSpaceSet F`. -/
theorem halfSpaceSet_restrict_ne_zero {F : Type} [Field F] [NumberField F]
    {g : HolomorphicHalfSpaceRing F} (hg : g ≠ 0) {z₀ : InfinitePlace F → ℂ} {r : ℝ}
    (hr : 0 < r) (hr_sub : Metric.ball z₀ r ⊆ halfSpaceSet F) :
    ∃ z₁ ∈ Metric.ball z₀ r, g.1 (fun w ↦ UpperHalfPlane.ofComplex (z₁ w)) ≠ 0 := by
  by_contra hall; push Not at hall
  have hz₀ : z₀ ∈ halfSpaceSet F := hr_sub (Metric.mem_ball_self hr)
  apply hg; ext τ
  let w : InfinitePlace F → ℂ := fun p ↦ (τ p : ℂ)
  have hw : w ∈ halfSpaceSet F := fun p ↦ (τ p).im_pos
  let Ω : Set ℂ := openLineVec z₀ w ⁻¹' halfSpaceSet F
  have hΩ_cont : Continuous (openLineVec z₀ w) :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hΩ_conv : Convex ℝ Ω := fun a ha b hb s t hs ht hst ↦ by
    have heq : openLineVec z₀ w ((s : ℂ) * a + (t : ℂ) * b) =
        s • openLineVec z₀ w a + t • openLineVec z₀ w b := by
      ext p; have hstC : (s : ℂ) + (t : ℂ) = 1 := by exact_mod_cast hst
      simp only [openLineVec, Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
      calc (1 - ((s : ℂ) * a + (t : ℂ) * b)) * z₀ p + ((s : ℂ) * a + (t : ℂ) * b) * w p
          = (((s : ℂ) + (t : ℂ)) - ((s : ℂ) * a + (t : ℂ) * b)) * z₀ p +
            ((s : ℂ) * a + (t : ℂ) * b) * w p := by rw [hstC]
        _ = (s : ℂ) * ((1 - a) * z₀ p + a * w p) + (t : ℂ) * ((1 - b) * z₀ p + b * w p) := by ring
    change openLineVec z₀ w ((s : ℂ) * a + (t : ℂ) * b) ∈ halfSpaceSet F
    rw [heq]; exact convex_halfSpaceSet ha hb hs ht hst
  have h0Ω : (0 : ℂ) ∈ Ω := by simpa [Ω, openLineVec] using hz₀
  have h1Ω : (1 : ℂ) ∈ Ω := by simpa [Ω, openLineVec] using hw
  let Gfn : (InfinitePlace F → ℂ) → ℂ := fun u ↦ g.1 (fun p ↦ UpperHalfPlane.ofComplex (u p))
  have han : AnalyticOnNhd ℂ (fun t : ℂ ↦ Gfn (openLineVec z₀ w t)) Ω := by
    refine DifferentiableOn.analyticOnNhd (fun t ht ↦ ?_) (isOpen_halfSpaceSet.preimage hΩ_cont)
    have hg_at : DifferentiableAt ℂ Gfn (openLineVec z₀ w t) :=
      (g.2 (openLineVec z₀ w t) ht).differentiableAt (isOpen_halfSpaceSet.mem_nhds ht)
    have hline : Differentiable ℂ (openLineVec z₀ w) :=
      ((differentiable_const (1 : ℂ)).sub differentiable_id).smul_const z₀ |>.add
        (differentiable_id.smul_const w)
    exact (hg_at.comp t (hline t)).differentiableWithinAt
  have hev0 : (fun t : ℂ ↦ Gfn (openLineVec z₀ w t)) =ᶠ[𝓝 (0 : ℂ)] 0 := by
    have hmem0 : openLineVec z₀ w 0 ∈ Metric.ball z₀ r := by
      simpa [openLineVec] using Metric.mem_ball_self (x := z₀) hr
    filter_upwards [hΩ_cont.continuousAt.eventually_mem (Metric.isOpen_ball.mem_nhds hmem0)]
      with t ht; exact hall _ ht
  have hval := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hΩ_conv.isPreconnected h0Ω hev0 h1Ω
  simpa [Gfn, openLineVec, w, UpperHalfPlane.ofComplex_apply_of_im_pos] using hval

end HalfSpaceIdentity

section ChartDensity

lemma exists_mem_chartOpen_of_nonempty {F : Type} [Field F] [NumberField F] {Y : Scheme.{0}}
    {U : Y.Opens} {sY : Y ⟶ Spec (.of ℂ)} (D : ComplexUniformisationData F Y U sY)
    (W : Y.Opens) [Nonempty W] : ∃ z, z ∈ chartOpen D W := by
  obtain ⟨⟨y, hyW⟩⟩ := ‹Nonempty W›
  obtain ⟨_, hτW, τ, rfl⟩ := D.h_dense.inter_open_nonempty W W.isOpen ⟨y, hyW⟩
  refine ⟨fun w ↦ (τ w : ℂ), fun w ↦ (τ w).im_pos, ?_⟩
  rw [D.family_of_halfSpace]
  exact fun x _ ↦ (Subsingleton.elim x (IsLocalRing.closedPoint ℂ)).symm ▸ hτW

lemma exists_mem_ball_chartOpen_of_nonempty {F : Type} [Field F] [NumberField F] {Y : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral Y] {U_ab : Y.Opens} {sY : Y ⟶ Spec (.of ℂ)}
    (D : ComplexUniformisationData F Y U_ab sY)
    (Uj : Y.Opens) (hUj : IsAffineOpen Uj) [Algebra ℂ Γ(Y, Uj)] (V : Set (InfinitePlace F → ℂ))
    (hV_eq : V = chartOpen D Uj) (ev : Γ(Y, Uj) →ₐ[ℂ] HolomorphicOnOpen F V)
    (hev_eval : ∀ x : Γ(Y, Uj), ∀ {z}, ∀ hz : z ∈ V,
      (ev x).eval hz = PointFn.ofSection x (.of ℂ) (D.family z))
    (hev_loc : ∀ x : Γ(Y, Uj), x ≠ 0 → ∀ z₀ ∈ V, ∀ ε > 0,
      ∃ z₁ ∈ Metric.ball z₀ ε, ∃ hz₁ : z₁ ∈ V, (ev x).eval hz₁ ≠ 0)
    (W : Y.Opens) [Nonempty W] {z₀ : InfinitePlace F → ℂ} (hz₀ : z₀ ∈ V) {ε : ℝ} (hε : 0 < ε) :
    ∃ z₁ ∈ Metric.ball z₀ ε, z₁ ∈ chartOpen D (Uj ⊓ W) := by
  have hUj_ne : Nonempty Uj :=
    ⟨⟨_, landsIn_iff_mem.mp ((hV_eq ▸ hz₀ : z₀ ∈ chartOpen D Uj)).2⟩⟩
  have hne_inter : ((Uj ⊓ W : Y.Opens) : Set Y).Nonempty :=
    ⟨genericPoint Y, Scheme.genericPoint_mem Uj, Scheme.genericPoint_mem W⟩
  obtain ⟨y, hyU, hyW⟩ := hne_inter
  obtain ⟨c, hc_le, hyc⟩ := hUj.exists_basicOpen_le (V := Uj ⊓ W) ⟨y, ⟨hyU, hyW⟩⟩ hyU
  have hc0 : c ≠ 0 := fun h0 ↦ by
    have hbot : Y.basicOpen c = ⊥ := h0 ▸ Scheme.basicOpen_zero Y Uj
    rw [hbot] at hyc; exact hyc
  obtain ⟨z₁, hz₁_ball, hz₁_V, hcz₁⟩ := hev_loc c hc0 z₀ hz₀ ε hε
  rw [hev_eval c hz₁_V] at hcz₁
  have hz₁_ch : z₁ ∈ chartOpen D Uj := hV_eq ▸ hz₁_V
  have hlands : New.LandsIn (D.family z₁) (Y.basicOpen c) :=
    (PointFn.landsIn_basicOpen hz₁_ch.2 c).mpr (Ne.isUnit hcz₁)
  exact ⟨z₁, hz₁_ball, hz₁_ch.1, fun x hx ↦ hc_le (hlands hx)⟩

lemma basicOpen_nonempty_of_ne_zero {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y]
    {W : Y.Opens} {b : Γ(Y, W)} (hb : b ≠ 0) : Nonempty (Y.basicOpen b) := by
  have hW : Nonempty W := by
    by_contra h; exact hb (Y.IsSheaf.section_ext fun x hx ↦ (h ⟨⟨x, hx⟩⟩).elim)
  have hgen := Scheme.genericPoint_mem W
  have hne : Y.presheaf.germ W (genericPoint Y) hgen b ≠ 0 := fun h ↦
    hb (AlgebraicGeometry.germ_injective_of_isIntegral Y (genericPoint Y) hgen
      (h.trans (map_zero _).symm))
  exact ⟨⟨genericPoint Y, (Y.mem_basicOpen (genericPoint Y) hgen (f := b)).mpr
    (isUnit_iff_ne_zero.mpr hne)⟩⟩

end ChartDensity

section PolyClear

def mvpolyClearDen {R : Type*} [CommRing R] [Algebra ℂ R] {g : ℕ}
    (num den : Fin g → R) (Q : MvPolynomial (Fin g) ℂ) (D : ℕ) : R :=
  ∑ m ∈ Q.support, Q.coeff m • ∏ i : Fin g, num i ^ m i * den i ^ (D - m i)

lemma map_mvpolyClearDen {R K : Type*} [CommRing R] [Algebra ℂ R] [CommRing K]
    [Algebra ℂ K] (φ : R →ₐ[ℂ] K) {g : ℕ} (num den : Fin g → R) (x : Fin g → K)
    (hx : ∀ i, φ (den i) * x i = φ (num i)) (Q : MvPolynomial (Fin g) ℂ) {D : ℕ}
    (hD : Q.totalDegree ≤ D) :
    φ (mvpolyClearDen num den Q D) =
      (∏ i : Fin g, φ (den i) ^ D) * MvPolynomial.eval₂Hom (algebraMap ℂ K) x Q := by
  rw [mvpolyClearDen, map_sum, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [map_smul, map_prod, Algebra.smul_def, mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hle : m i ≤ D := by
    have h1 : m i ≤ ∑ j : Fin g, m j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have h2 : ∑ j : Fin g, m j = m.sum (fun _ e ↦ e) :=
      (Finsupp.sum_fintype m (fun _ e ↦ e) fun _ ↦ rfl).symm
    exact h1.trans (h2 ▸ (MvPolynomial.le_totalDegree hm).trans hD)
  rw [map_mul, map_pow, map_pow, ← hx i, mul_pow]
  calc φ (den i) ^ m i * x i ^ m i * φ (den i) ^ (D - m i)
      = (φ (den i) ^ m i * φ (den i) ^ (D - m i)) * x i ^ m i := by ring
    _ = φ (den i) ^ D * x i ^ m i := by rw [← pow_add, Nat.add_sub_cancel' hle]

def pointEvalAlgHom {F : Type} [Field F] [NumberField F] {Y : Scheme.{0}} {U : Y.Opens}
    {sY : Y ⟶ Spec (.of ℂ)} (D : ComplexUniformisationData F Y U sY) (W : Y.Opens)
    {z : InfinitePlace F → ℂ} (hz : z ∈ chartOpen D W) :
    letI : Y.Over (Spec (.of ℂ)) := ⟨sY⟩
    letI : Algebra ℂ Γ(Y, W) := ((Y.baseRingToStructurePresheaf ℂ).app (op W)).hom.toAlgebra
    Γ(Y, W) →ₐ[ℂ] ℂ :=
  letI : Y.Over (Spec (.of ℂ)) := ⟨sY⟩
  letI : Algebra ℂ Γ(Y, W) := ((Y.baseRingToStructurePresheaf ℂ).app (op W)).hom.toAlgebra
  { toFun := fun s ↦ PointFn.ofSection s (.of ℂ) (D.family z)
    map_one' := by change PointFn.ofSection (1 : Γ(Y, W)) (.of ℂ) (D.family z) = 1; rw [ofSection_eq hz.2, map_one]
    map_mul' a b := by
      change PointFn.ofSection (a * b) (.of ℂ) (D.family z) =
        PointFn.ofSection a (.of ℂ) (D.family z) * PointFn.ofSection b (.of ℂ) (D.family z)
      rw [ofSection_eq hz.2, ofSection_eq hz.2, ofSection_eq hz.2, map_mul]
    map_zero' := by change PointFn.ofSection (0 : Γ(Y, W)) (.of ℂ) (D.family z) = 0; rw [ofSection_eq hz.2, map_zero]
    map_add' a b := by
      change PointFn.ofSection (a + b) (.of ℂ) (D.family z) =
        PointFn.ofSection a (.of ℂ) (D.family z) + PointFn.ofSection b (.of ℂ) (D.family z)
      rw [ofSection_eq hz.2, ofSection_eq hz.2, ofSection_eq hz.2, map_add]
    commutes' c := D.algebraMap_eval W c hz }

def germToFFAlgHom {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y]
    (sY : Y ⟶ Spec (.of ℂ)) (W : Y.Opens) [Nonempty W] :
    letI : Y.Over (Spec (.of ℂ)) := ⟨sY⟩
    letI : Algebra ℂ Γ(Y, W) := ((Y.baseRingToStructurePresheaf ℂ).app (op W)).hom.toAlgebra
    Γ(Y, W) →ₐ[ℂ] Y.functionField :=
  letI : Y.Over (Spec (.of ℂ)) := ⟨sY⟩
  letI : Algebra ℂ Γ(Y, W) := ((Y.baseRingToStructurePresheaf ℂ).app (op W)).hom.toAlgebra
  { toFun := fun s ↦ Y.germToFunctionField W s
    map_one' := map_one _
    map_mul' := map_mul _
    map_zero' := map_zero _
    map_add' := map_add _
    commutes' c := by
      change (Y.germToFunctionField W).hom (((Y.baseRingToStructurePresheaf ℂ).app (op W)).hom c) =
        algebraMap ℂ Y.functionField c
      rw [Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
        Scheme.baseRingToFunctionField_eq_comp_appLE ℂ Y W,
        Scheme.baseRingToStructurePresheaf_app_eq_appLE]; rfl }

/-- Algebraic rational function `u ∈ Y.functionField` agrees generically on `D` with `num / den`. -/
def MatchesRat {F : Type} [Field F] [NumberField F] {Y : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral Y] {U : Y.Opens}
    {sY : Y ⟶ Spec (.of ℂ)} (D : ComplexUniformisationData F Y U sY)
    (u : Y.functionField) (num den : HolomorphicHalfSpaceRing F) : Prop :=
  ∃ (W : Y.Opens) (_ : Nonempty W) (a b : Γ(Y, W)), b ≠ 0 ∧
    Y.germToFunctionField W b * u = Y.germToFunctionField W a ∧
    ∀ (z : InfinitePlace F → ℂ), z ∈ chartOpen D W →
      PointFn.ofSection a (.of ℂ) (D.family z) * den.1 (fun w ↦ UpperHalfPlane.ofComplex (z w)) =
        PointFn.ofSection b (.of ℂ) (D.family z) * num.1 (fun w ↦ UpperHalfPlane.ofComplex (z w))

/-- Construct `MatchesRat` directly from global sections evaluated via `hodgeEval`. -/
lemma matchesRat_of_hodgeSections {F : Type} [Field F] [NumberField F]
    (H : HodgeSectionFamily F) [AlgebraicGeometry.IsIntegral H.fam.Y] [Module ℂ Γ(H.ℒ.obj, ⊤)]
    (hMod : letI : H.fam.Y.Over (Spec (.of ℂ)) := ⟨H.fam.sY⟩
      ∀ (c : ℂ) (s : Γ(H.ℒ.obj, ⊤)),
        c • s = ((H.fam.Y.baseRingToStructurePresheaf ℂ).app (op ⊤)).hom c • s)
    {U₀ : H.fam.Y.Opens} (e₀ : _root_.SheafOfModules.free (R := H.fam.Y.ringCatSheaf.over U₀) PUnit ≅
      H.ℒ.obj.over U₀) (hU₀ : Dense (U₀ : Set H.fam.Y))
    (s_num s_den : Γ(H.ℒ.obj, ⊤)) (hs_den : s_den ≠ 0) :
    let u := Scheme.Modules.rationalFunction H.ℒ.obj e₀ hU₀ ⊤ s_num /
      Scheme.Modules.rationalFunction H.ℒ.obj e₀ hU₀ ⊤ s_den
    MatchesRat H.fam.D u (hodgeEval H hMod s_num) (hodgeEval H hMod s_den) := by
  have hU₀_ne : Nonempty U₀ := by
    obtain ⟨y, _, hy⟩ := hU₀.inter_open_nonempty ⊤ isOpen_univ Set.univ_nonempty
    exact ⟨⟨y, hy⟩⟩
  let g₀ := Scheme.Modules.trivializationGenerator H.ℒ.obj e₀
  obtain ⟨a, ha, -⟩ := Scheme.Modules.existsUnique_eq_smul_map_trivializationGenerator H.ℒ.obj e₀
    (𝟙 U₀) (H.ℒ.obj.presheaf.map (homOfLE le_top : U₀ ⟶ ⊤).op s_num)
  obtain ⟨b, hb, -⟩ := Scheme.Modules.existsUnique_eq_smul_map_trivializationGenerator H.ℒ.obj e₀
    (𝟙 U₀) (H.ℒ.obj.presheaf.map (homOfLE le_top : U₀ ⟶ ⊤).op s_den)
  have ha' : H.ℒ.obj.presheaf.map (homOfLE le_top : U₀ ⟶ ⊤).op s_num = a • g₀ := by simpa using ha
  have hb' : H.ℒ.obj.presheaf.map (homOfLE le_top : U₀ ⟶ ⊤).op s_den = b • g₀ := by simpa using hb
  have hb0 : b ≠ 0 := fun h0 ↦ hs_den <| by
    have hmap : H.ℒ.obj.presheaf.map (homOfLE le_top : U₀ ⟶ ⊤).op s_den = 0 := by rw [hb', h0, zero_smul]
    exact InvertibleSheaf.map_injective_of_isIntegral H.ℒ (homOfLE le_top) (hmap.trans (map_zero _).symm)
  refine ⟨U₀, hU₀_ne, a, b, hb0, ?_, fun z hz ↦ ?_⟩
  · have hr_num : Scheme.Modules.rationalFunction H.ℒ.obj e₀ hU₀ ⊤ s_num =
        H.fam.Y.germToFunctionField U₀ a * Scheme.Modules.rationalFunction H.ℒ.obj e₀ hU₀ U₀ g₀ := by
      rw [← Scheme.Modules.rationalFunction_map H.ℒ.obj e₀ hU₀ (homOfLE le_top : U₀ ⟶ ⊤) s_num, ha',
        Scheme.Modules.rationalFunction_smul]
    have hr_den : Scheme.Modules.rationalFunction H.ℒ.obj e₀ hU₀ ⊤ s_den =
        H.fam.Y.germToFunctionField U₀ b * Scheme.Modules.rationalFunction H.ℒ.obj e₀ hU₀ U₀ g₀ := by
      rw [← Scheme.Modules.rationalFunction_map H.ℒ.obj e₀ hU₀ (homOfLE le_top : U₀ ⟶ ⊤) s_den, hb',
        Scheme.Modules.rationalFunction_smul]
    have hg0_ne : Scheme.Modules.rationalFunction H.ℒ.obj e₀ hU₀ U₀ g₀ ≠ 0 :=
      (Scheme.Modules.isUnit_rationalFunction_trivializationGenerator H.ℒ.obj e₀ hU₀ e₀).ne_zero
    have hb_ff : H.fam.Y.germToFunctionField U₀ b ≠ 0 := fun h0 ↦
      hb0 (H.fam.Y.germToFunctionField_injective U₀ (h0.trans (map_zero _).symm))
    change H.fam.Y.germToFunctionField U₀ b * _ = _
    rw [hr_num, hr_den, mul_div_mul_right _ _ hg0_ne, mul_div_cancel₀ _ hb_ff]
  · have hz_top : z ∈ chartOpen H.fam.D ⊤ := ⟨hz.1, landsIn_top⟩
    have hev (s : Γ(H.ℒ.obj, ⊤)) (r : Γ(H.fam.Y, U₀))
        (hr : H.ℒ.obj.presheaf.map (homOfLE le_top : U₀ ⟶ ⊤).op s = r • g₀) :
        (hodgeEval H hMod s).1 (fun w ↦ UpperHalfPlane.ofComplex (z w)) =
          PointFn.ofSection r (.of ℂ) (H.fam.D.family z) * (hodgeEvalOpen H U₀ g₀).eval hz := by
      have h1 : (hodgeEval H hMod s).1 (fun w ↦ UpperHalfPlane.ofComplex (z w)) =
          (hodgeEvalOpen H ⊤ s).eval hz_top := by
        change (hodgeEvalOpen H ⊤ s).eval _ = (hodgeEvalOpen H ⊤ s).eval hz_top
        congr 1; funext w; exact congrArg (fun p : UpperHalfPlane ↦ (p : ℂ)) (UpperHalfPlane.ofComplex_apply_of_im_pos (hz.1 w))
      rw [h1, ← hodgeEvalOpen_map H (homOfLE le_top) s hz, hr, hodgeEvalOpen_smul,
        HolomorphicOnOpen.eval_mul]; rfl
    rw [hev s_num a ha', hev s_den b hb']; ring

lemma mvpoly_nonzero_on_halfSpace {F : Type} [Field F] [NumberField F]
    {f₀ : HolomorphicHalfSpaceRing F} {f_basis : Fin (Fintype.card (InfinitePlace F)) → HolomorphicHalfSpaceRing F}
    (hf₀_ne : f₀ ≠ 0)
    (hx_algIndep : letI : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
      Function.Injective (MvPolynomial.eval₂Hom
        (algebraMap ℂ (FractionRing (HolomorphicHalfSpaceRing F)))
        (fun k ↦ algebraMap (HolomorphicHalfSpaceRing F) _ (f_basis k) /
          algebraMap (HolomorphicHalfSpaceRing F) _ f₀)))
    {Q : MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ} (hQ : Q ≠ 0) :
    mvpolyClearDen f_basis (fun _ ↦ f₀) Q Q.totalDegree ≠ 0 := by
  let _ : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
  intro h0
  let φ : HolomorphicHalfSpaceRing F →ₐ[ℂ] FractionRing (HolomorphicHalfSpaceRing F) :=
    IsScalarTower.toAlgHom ℂ _ _
  have hmap := congrArg φ h0
  rw [map_mvpolyClearDen φ f_basis (fun _ ↦ f₀)
    (fun k ↦ φ (f_basis k) / φ f₀) (fun k ↦ mul_div_cancel₀ _ (fun h ↦
      hf₀_ne ((IsFractionRing.injective _ _) (h.trans (map_zero _).symm)))) Q le_rfl,
    map_zero] at hmap
  have hden : (∏ _ : Fin (Fintype.card (InfinitePlace F)), φ f₀ ^ Q.totalDegree) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ fun h ↦
      hf₀_ne ((IsFractionRing.injective _ _) (h.trans (map_zero _).symm))
  exact hQ (hx_algIndep (((mul_eq_zero.mp hmap).resolve_left hden).trans (map_zero _).symm))

lemma mvpolyClearDen_eval_halfSpace {F : Type} [Field F] [NumberField F]
    (f_basis : Fin (Fintype.card (InfinitePlace F)) → HolomorphicHalfSpaceRing F)
    (f₀ : HolomorphicHalfSpaceRing F) (Q : MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ)
    {τ : HilbertHalfSpace F} (hf₀ : f₀.1 τ ≠ 0) :
    (mvpolyClearDen f_basis (fun _ ↦ f₀) Q Q.totalDegree).1 τ =
      (f₀.1 τ ^ Q.totalDegree) ^ Fintype.card (InfinitePlace F) *
        MvPolynomial.eval (fun i ↦ (f_basis i).1 τ / f₀.1 τ) Q := by
  let ev : HolomorphicHalfSpaceRing F →ₐ[ℂ] ℂ :=
    { toFun := fun g ↦ g.1 τ, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
  have h := map_mvpolyClearDen ev f_basis (fun _ ↦ f₀) (fun i ↦ (f_basis i).1 τ / f₀.1 τ)
    (fun i ↦ mul_div_cancel₀ _ hf₀) Q le_rfl
  change (mvpolyClearDen f_basis (fun _ ↦ f₀) Q Q.totalDegree).1 τ =
    (∏ _ : Fin (Fintype.card (InfinitePlace F)), f₀.1 τ ^ Q.totalDegree) *
      MvPolynomial.eval₂Hom (algebraMap ℂ ℂ) (fun i ↦ (f_basis i).1 τ / f₀.1 τ) Q at h
  simpa [Finset.prod_const, Finset.card_univ] using h

end PolyClear

end Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
