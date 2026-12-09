module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.HigherLevelModelSetup
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.LevelThetaQSeries
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.ThetaNormDivisionSystem
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.LevelSegreSetup
import Lib.HilbertModularForms.Geometry.Engine.RMThetaHolomorphic
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar

/-!
# Joint Higher-Level Theta-Null Closure `C0_join` and Segre `q`-Expansion Chart (`M2b`)
Constructs `C0_join ⊆ MD.C0_big ×_{Spec O_big} MD.C0_r`, its Segre embedding `joinNullBundle`,
affine cusp chart `V₀_join`, and `q`-expansion hom `joinNullChartToFormalQSeries`.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsLocalRing Limits NumberField Over
open TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open Lib.HilbertModularForms.Geometry.Engine.BaseChange
open New New.LineBundle New.ProjSpace New.Variety New.Variety.ThetaNull
open scoped nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
section JoinNullChart

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr3 : 3 ≤ r} {hpad : RMHasPadding F r 1} {i : ℕ}
  {h_deg : IsCutDegree (RMLevelIndex P e (r * r * n)) i r (rmThetaRank P e n r)}
  [Fintype (RMLevelIndex P e (r * r * n))] [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {M m p : ℕ} [NeZero M] [NeZero m] [Fact p.Prime]
  {G : GlobalAugmentedSetup P he hn hr hr3 hpad i h_deg M m}
  {hpD : ¬ p ∣ Nat.card (RMLevelIndex P e (r * r * n)) * M * m}
  [NeZero (Nat.card (RMLevelIndex P e (r * r * n)) * M * m)]
  {S : LocalCompletionSetup (M * m) (Nat.card (RMLevelIndex P e (r * r * n)) * M * m) p hpD}
  {par : ThetaHigherLevelParams P he hn hr hr3 i p}
  {ζ_T : (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m)ˣ}
  {hζ_T : G.ιO ζ_T = zetaLevelComplex P e n r}

/-- Base ring `O_big` for `MD`. -/
abbrev JoinOBig (_MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T) : Type :=
  CycAway (Nat.card (RMLevelIndex P e (par.r_big * par.r_big * n)) * (M * m))
    (Nat.card (RMLevelIndex P e (par.r_big * par.r_big * n)) *
      (Nat.card (RMLevelIndex P e (r * r * n)) * M * m))

/-- Two-factor target `(MD.C0_big, MD.C0_r)` over `Spec O_big`. -/
def rmJoinNullTarget (MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T) :
    Bool → Over (Spec (CommRingCat.of (JoinOBig MD))) | false => MD.C0_big.scheme | true => MD.C0_r.scheme

/-- Complex points `(MD.C0_big.point τ, MD.C0_r.point τ)` into `rmJoinNullTarget MD`. -/
def rmJoinNullPts (MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T) :
    (b : Bool) → HilbertHalfSpace F →
      let _ := MD.instNeZero_Mbig
      (Over.mk (Spec.map (CommRingCat.ofHom MD.B.ιO_big)) ⟶ rmJoinNullTarget MD b)
  | false, τ => MD.C0_big.point τ | true, τ => MD.C0_r.point τ

/-- Joint augmented theta-null reduced closure `C0_join ⊆ MD.C0_big ×_{Spec O_big} MD.C0_r`. -/
abbrev RMJoinNullClosure (MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T) : Type 1 :=
  ReducedClosure (rmJoinNullPts MD)

/-- First projection `C0_join ⟶ MD.C0_big`. -/
def joinNullProjBig {MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T}
    (C0_j : RMJoinNullClosure MD) : C0_j.scheme ⟶ MD.C0_big.scheme := C0_j.proj false

/-- Second projection `C0_join ⟶ MD.C0_r`. -/
def joinNullProjR {MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T}
    (C0_j : RMJoinNullClosure MD) : C0_j.scheme ⟶ MD.C0_r.scheme := C0_j.proj true

theorem isProper_joinNull {MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T}
    (C0_j : RMJoinNullClosure MD) : IsProper C0_j.scheme.hom := by
  let MProp : MorphismProperty Scheme.{0} := @IsProper
  let Q : ObjectProperty (Over (Spec (.of (JoinOBig MD)))) := MorphismProperty.overObj MProp
  have : MProp.RespectsIso := MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : Q.IsClosedUnderIsomorphisms := inferInstanceAs <| (MProp.overObj (X := Spec (.of (JoinOBig MD)))).IsClosedUnderIsomorphisms
  have : Q.IsClosedUnderLimitsOfShape (Discrete PEmpty.{1}) :=
    inferInstanceAs <| (MProp.overObj (X := Spec (.of (JoinOBig MD)))).IsClosedUnderLimitsOfShape _
  have : Q.IsClosedUnderBinaryProducts := by
    refine .mk' ?_; rintro _ ⟨H, hH⟩
    have : HasLimit (Limits.pair (H.obj ⟨.left⟩) (H.obj ⟨.right⟩)) := Limits.hasLimit_of_iso (Limits.diagramIsoPair H)
    have h_pb := Over.isPullback_of_binaryFan_isLimit _
      (Limits.limit.isLimit (Limits.pair (H.obj ⟨.left⟩) (H.obj ⟨.right⟩)))
    have h_mem := MorphismProperty.comp_mem @IsProper _ _
      (MorphismProperty.of_isPullback h_pb (hH ⟨.left⟩)) (hH ⟨.right⟩)
    rw [Over.w] at h_mem
    exact Q.prop_of_iso (Limits.HasLimit.isoOfNatIso (Limits.diagramIsoPair H)).symm h_mem
  have : Q.IsClosedUnderFiniteProducts := .mk'
  have h_fac : ∀ b : Bool, IsProper (rmJoinNullTarget MD b).hom
    | false => isProper_rmAugNullClosure MD.C0_big
    | true => isProper_rmAugNullClosure MD.C0_r
  rw [← C0_j.incl.w]
  exact MorphismProperty.comp_mem @IsProper C0_j.incl.left _ inferInstance (Q.prop_product h_fac)

theorem isProper_joinNullProjR {MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T}
    (C0_j : RMJoinNullClosure MD) : IsProper (joinNullProjR C0_j).left := by
  have : IsProper C0_j.scheme.hom := isProper_joinNull C0_j
  have : IsProper MD.C0_r.scheme.hom := isProper_rmAugNullClosure MD.C0_r
  have : IsProper ((joinNullProjR C0_j).left ≫ MD.C0_r.scheme.hom) := by rwa [Over.w (joinNullProjR C0_j)]
  exact IsProper.of_comp (joinNullProjR C0_j).left MD.C0_r.scheme.hom

/-- Coordinate index type per `Bool` factor of the Segre bundle on `C0_join`. -/
def joinNullIdx (_MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T) : Bool → Type
  | false => RMLevelIndex P e (par.r_big * par.r_big * n) ⊕ Unit
  | true => RMLevelIndex P e (r * r * n) ⊕ Unit

/-- Base chart index `(Sum.inl 0, Sum.inl 0)` for `joinNullBundle`. -/
def joinNullBaseIdx (MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T) :
    ∀ b : Bool, joinNullIdx MD b | false => Sum.inl 0 | true => Sum.inl 0

/-- Segre line bundle on `C0_join` from `(rmAugC0Bundle MD.C0_big, rmAugC0Bundle MD.C0_r)`. -/
def joinNullBundle {MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T}
    (C0_j : RMJoinNullClosure MD) : LineBundle C0_j.scheme.left (∀ b : Bool, joinNullIdx MD b) :=
  LineBundle.pi fun b : Bool ↦ match b with
    | false => (rmAugC0Bundle MD.C0_big).pull (joinNullProjBig C0_j).left
    | true => (rmAugC0Bundle MD.C0_r).pull (joinNullProjR C0_j).left

theorem isProjEmbedding_joinNullBundle {MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T}
    (C0_j : RMJoinNullClosure MD) : (joinNullBundle C0_j).IsProjEmbedding C0_j.scheme.hom := by
  have _ : IsProper C0_j.scheme.hom := isProper_joinNull C0_j
  let N : (b : Bool) → LineBundle (rmJoinNullTarget MD b).left (joinNullIdx MD b)
    | false => rmAugC0Bundle MD.C0_big | true => rmAugC0Bundle MD.C0_r
  have hN : ∀ b : Bool, (N b).IsProjEmbedding (rmJoinNullTarget MD b).hom
    | false => isProjEmbedding_rmAugC0Bundle MD.C0_big | true => isProjEmbedding_rmAugC0Bundle MD.C0_r
  have hpi := isProjEmbedding_pi (W := C0_j.scheme) C0_j.proj hN (fun h ↦ C0_j.hom_ext h)
  have hEq : (LineBundle.pi fun b : Bool ↦ (N b).pull (C0_j.proj b).left) = joinNullBundle C0_j := by
    congr 1; funext b; cases b <;> rfl
  rwa [hEq] at hpi

/-- Standard affine cusp chart `V₀_join := q0_big⁻¹ V₀_big ⊓ q0_r⁻¹ V₀_r` on `C0_join`. -/
def joinNullV0 {MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T}
    (C0_j : RMJoinNullClosure MD) : C0_j.scheme.left.Opens :=
  (joinNullBundle C0_j).opens (joinNullBaseIdx MD)

theorem isAffineOpen_joinNullV0 {MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T}
    (C0_j : RMJoinNullClosure MD) : IsAffineOpen (joinNullV0 C0_j) := by
  let _ : Fintype (RMLevelIndex P e (par.r_big * par.r_big * n)) := MD.instFin_big
  let _ : ∀ b : Bool, Finite (joinNullIdx MD b) := fun b ↦ by cases b <;> dsimp [joinNullIdx] <;> infer_instance
  exact Classical.choose ((isProjEmbedding_joinNullBundle C0_j).exists_affine_chart (joinNullBaseIdx MD))

theorem joinNullV0_le_big {MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T}
    (C0_j : RMJoinNullClosure MD) :
    joinNullV0 C0_j ≤ (joinNullProjBig C0_j).left ⁻¹ᵁ (rmAugC0Bundle MD.C0_big).opens (Sum.inl 0) := iInf_le _ false

theorem joinNullV0_le_r {MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T}
    (C0_j : RMJoinNullClosure MD) :
    joinNullV0 C0_j ≤ (joinNullProjR C0_j).left ⁻¹ᵁ (rmAugC0Bundle MD.C0_r).opens (Sum.inl 0) := iInf_le _ true

omit [Fintype (RMLevelIndex P e (r * r * n))] [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))] in
theorem hle_aug_r_big : (rmAugQLattice P he hn hr : FractionalIdeal (𝓞 F)⁰ F) ≤ par.M_hi_big :=
  (rmAugQLattice_le_rmLevelTorsionQLattice P he hn hr i).trans le_sup_right

private lemma clear_denom_eval₂' {σ R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a : σ → S)
    (u uinv : S) (hu : u * uinv = 1) (Q : MvPolynomial σ R) :
    u ^ Q.totalDegree * MvPolynomial.eval₂ φ (fun k ↦ a k * uinv) Q =
      ∑ s ∈ Q.support, φ (Q.coeff s) * u ^ (Q.totalDegree - s.sum fun _ d ↦ d) *
        ∏ k ∈ s.support, a k ^ s k := by
  rw [MvPolynomial.eval₂_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hpow : u ^ Q.totalDegree = u ^ (Q.totalDegree - s.sum fun _ d ↦ d) * ∏ k ∈ s.support, u ^ s k := by
    rw [Finset.prod_pow_eq_pow_sum, ← pow_add]; congr 1; exact (Nat.sub_add_cancel (MvPolynomial.le_totalDegree hs)).symm
  change u ^ Q.totalDegree * (φ (Q.coeff s) * ∏ k ∈ s.support, (a k * uinv) ^ s k) = _
  rw [hpow, show u ^ (Q.totalDegree - s.sum fun _ d ↦ d) * (∏ k ∈ s.support, u ^ s k) *
      (φ (Q.coeff s) * ∏ k ∈ s.support, (a k * uinv) ^ s k) =
      φ (Q.coeff s) * u ^ (Q.totalDegree - s.sum fun _ d ↦ d) *
      ((∏ k ∈ s.support, u ^ s k) * ∏ k ∈ s.support, (a k * uinv) ^ s k) by ring]
  congr 1; rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [mul_pow, mul_left_comm, ← mul_pow, hu, one_pow, mul_one]

private lemma rmAugNullCoords_inl_zero_at_I_ne_zero' (he : IsOddPolChoice P p0 e) (hn : Odd n)
    {r' : ℕ} (hr' : Odd r') :
    rmAugNullCoords P e n r' (fun _ ↦ ⟨Complex.I, by simp⟩) (Sum.inl 0) ≠ 0 := by
  let τ₀ : HilbertHalfSpace F := fun _ ↦ ⟨Complex.I, by simp⟩
  refine pow_ne_zero _ fun h0 ↦ ?_
  have hsum := hasSum_rmLevelThetaCoord_zero_eq_qSeries P he hn hr' τ₀ 0
  let M_th := rmThetaQLattice P he.2.1 (mul_ne_zero (mul_ne_zero hr'.pos.ne' hr'.pos.ne') hn.pos.ne')
  have hre_nn (ν : PosSupport M_th) :
      0 ≤ ((rmLevelThetaNullQSeries P he hn hr' 0 (zetaLevelComplex P e n r')).coeff ν * eF ν.1 τ₀).re := by
    have hk : (rmLevelThetaNullQSeries P he hn hr' 0 (zetaLevelComplex P e n r')).coeff ν =
        ((finite_rmLevelQuadExp_fiber P he.2.1 hn.pos.ne' (r := r') 0 ν.1).toFinset.card : ℂ) := by
      simp [rmLevelThetaNullQSeries, rmLevelPhaseInt, show rmLevelU0 P e (r' * r' * n) 0 = 0 from by simp [rmLevelU0],
        show rmLevelU1 P e (r' * r' * n) 0 = 0 from by simp [rmLevelU1]]
    have heF_pos : eF ν.1 τ₀ = (Real.exp (-2 * Real.pi * ∑ w : InfinitePlace F, realEmb w ν.1) : ℂ) := by
      simp only [eF, τ₀, Complex.ofReal_exp]; congr 1
      rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_sum,
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [show (2 : ℂ) * Real.pi * I * (((realEmb w ν.1 : ℝ) : ℂ) * I) =
        (((realEmb w ν.1 : ℝ) : ℂ) * (2 * Real.pi)) * I ^ 2 by ring, Complex.I_sq]; ring
    rw [hk, heF_pos, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]; positivity
  have hge1 : 1 ≤ (rmLevelThetaCoord P e n r' τ₀ 0 0).re :=
    (by rw [rmLevelThetaNullQSeries_constCoeff_zero, one_mul]; simp [PosSupport.zero, eF] :
      ((rmLevelThetaNullQSeries P he hn hr' 0 (zetaLevelComplex P e n r')).coeff (PosSupport.zero M_th) *
        eF (PosSupport.zero M_th).1 τ₀).re = 1) ▸
      le_hasSum (Complex.reCLM.hasSum hsum) (PosSupport.zero M_th) fun ν _ ↦ hre_nn ν
  rw [h0, Complex.zero_re] at hge1; linarith

private lemma formalQSeriesOfLe_map {M₁ M₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hle : (M₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ M₂) {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    (φ : R₁ →+* R₂) (f : FormalQSeries F M₁ R₁) :
    TateCuspData.mapFormalQSeries φ (formalQSeriesOfLe hle R₁ f) =
      formalQSeriesOfLe hle R₂ (TateCuspData.mapFormalQSeries φ f) := by
  classical
  ext ν; change φ (if h : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) then f.coeff ⟨ν.1, h, ν.2.2⟩ else 0) =
    if h : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) then φ (f.coeff ⟨ν.1, h, ν.2.2⟩) else 0; split_ifs <;> simp

private lemma analyticAt_rmAugNullCoords (he : IsOddPolChoice P p0 e) (hn : Odd n) {r' : ℕ} (hr' : Odd r')
    (j : RMLevelIndex P e (r' * r' * n) ⊕ Unit) {τ₀ : InfinitePlace F → ℂ} (hτ₀ : τ₀ ∈ halfSpaceSet F) :
    AnalyticAt ℂ (fun τ ↦ rmAugNullCoords P e n r' (fun w ↦ UpperHalfPlane.ofComplex (τ w)) j) τ₀ := by
  rcases j with s | ⟨⟩
  · refine ((rmLevelThetaCoord_levelLift_scaled_analyticAt_tau P he hn.pos.ne' (r' * r' * n) 0 s hτ₀).pow
        (4 * 2 ^ Module.finrank ℚ F)).congr (Filter.Eventually.of_forall fun τ ↦ ?_)
    simp [rmAugNullCoords, rmLevelLift_zero,
      show rmGaussFactor e (r' * r' * n) (fun w ↦ UpperHalfPlane.ofComplex (τ w)) 0 = 1 from by simp [rmGaussFactor]]
  · exact analyticAt_rmAugE0 P he hn hr' hτ₀

private lemma isConvergentQSeries_rmAugNullNum_map (he : IsOddPolChoice P p0 e) (hn : Odd n) {r' : ℕ} (hr' : Odd r')
    {R : Type*} [CommRing R] (ι : R →+* ℂ) (ζ : Rˣ) (hζ : ι ζ = zetaLevelComplex P e n r')
    (j : RMLevelIndex P e (r' * r' * n) ⊕ Unit) :
    IsConvergentQSeries (TateCuspData.mapFormalQSeries ι (rmAugNullNumQSeries P he hn hr' j ζ))
      (fun τ ↦ rmAugNullCoords P e n r' τ j) := by
  have hζu : Units.map ι.toMonoidHom ζ = zetaLevelComplex P e n r' := Units.ext hζ
  rw [rmAugNullNumQSeries.eq_def]; rcases j with s | ⟨⟩
  · rw [map_pow, rmThetaQLatticeToAug_map, rmLevelThetaNullQSeries_map, hζu]
    exact (isConvergentQSeries_rmLevelThetaNull_aug P he hn hr' s).pow _
  · rw [rmAugE0QSeries_map]; exact isConvergentQSeries_rmAugNullNum P he hn hr' (Sum.inr ())

/-- Segre ratio `q`-series `(f_big(k false) * f_r(k true))` in `FormalQSeries F par.M_hi_big O_big`. -/
def joinNullRatioQSeries (MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T)
    (k : ∀ b : Bool, joinNullIdx MD b) : FormalQSeries F par.M_hi_big (JoinOBig MD) :=
  formalQSeriesOfLe le_sup_left _ (rmAugNullRatioQSeries P he hn par.hr_big_odd (k false) MD.ζ_big) *
    formalQSeriesOfLe (hle_aug_r_big (he := he) (hn := hn) (hr := hr) (par := par)) _
      (rmAugNullRatioQSeries P he hn hr (k true) MD.ζ_T_big)

/-- Vanishing of `eval₂` on the kernel of `π₀_join` via complex analytic convergence. -/
theorem eval₂_joinNullRatio_eq_zero_of_vanish
    {MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T}
    (C0_j : RMJoinNullClosure MD)
    {π₀ : MvPolynomial (∀ b : Bool, joinNullIdx MD b) (CommRingCat.of (JoinOBig MD)) →+*
      Γ(C0_j.scheme.left, joinNullV0 C0_j)}
    (hπ₀ : ∀ {A : CommRingCat} {t : Spec A ⟶ C0_j.scheme.left},
      LandsIn t (joinNullV0 C0_j) → ∀ Q,
      PointFn.ofSection (π₀ Q) A t =
        MvPolynomial.eval₂Hom (Spec.preimage (t ≫ C0_j.scheme.hom)).hom
          (fun k ↦ (joinNullBundle C0_j).transition (joinNullBaseIdx MD) k A t) Q)
    {Q : MvPolynomial (∀ b : Bool, joinNullIdx MD b) (CommRingCat.of (JoinOBig MD))} (hQ : Q ∈ RingHom.ker π₀) :
    MvPolynomial.eval₂ FormalQSeries.constHom (joinNullRatioQSeries MD) Q = 0 := by
  let _ := MD.instNeZero_Mbig
  let O_big := JoinOBig MD
  let hle_big : (rmAugQLattice P he hn par.hr_big_odd : FractionalIdeal (𝓞 F)⁰ F) ≤ par.M_hi_big := le_sup_left
  let hle_r := hle_aug_r_big (F := F) (P := P) (he := he) (hn := hn) (hr := hr) (i := i) (par := par)
  let num (k : ∀ b : Bool, joinNullIdx MD b) : FormalQSeries F par.M_hi_big O_big :=
    formalQSeriesOfLe hle_big O_big (rmAugNullNumQSeries P he hn par.hr_big_odd (k false) MD.ζ_big) *
      formalQSeriesOfLe hle_r O_big (rmAugNullNumQSeries P he hn hr (k true) MD.ζ_T_big)
  let denom : FormalQSeries F par.M_hi_big O_big :=
    formalQSeriesOfLe hle_big O_big (rmAugNullDenomQSeries P he hn par.hr_big_odd MD.ζ_big) *
      formalQSeriesOfLe hle_r O_big (rmAugNullDenomQSeries P he hn hr MD.ζ_T_big)
  let uinv : FormalQSeries F par.M_hi_big O_big :=
    formalQSeriesOfLe hle_big O_big ↑((isUnit_rmAugNullDenomQSeries P he hn par.hr_big_odd MD.ζ_big).unit⁻¹) *
      formalQSeriesOfLe hle_r O_big ↑((isUnit_rmAugNullDenomQSeries P he hn hr MD.ζ_T_big).unit⁻¹)
  have huuinv : denom * uinv = 1 := by
    dsimp only [denom, uinv]
    calc _ = (formalQSeriesOfLe hle_big O_big (rmAugNullDenomQSeries P he hn par.hr_big_odd MD.ζ_big *
              ↑((isUnit_rmAugNullDenomQSeries P he hn par.hr_big_odd MD.ζ_big).unit⁻¹))) *
            (formalQSeriesOfLe hle_r O_big (rmAugNullDenomQSeries P he hn hr MD.ζ_T_big *
              ↑((isUnit_rmAugNullDenomQSeries P he hn hr MD.ζ_T_big).unit⁻¹))) := by rw [map_mul, map_mul]; ring
      _ = 1 := by
            rw [(isUnit_rmAugNullDenomQSeries P he hn par.hr_big_odd MD.ζ_big).mul_val_inv,
              (isUnit_rmAugNullDenomQSeries P he hn hr MD.ζ_T_big).mul_val_inv, map_one, map_one, mul_one]
  have hrat (k) : joinNullRatioQSeries MD k = num k * uinv := by
    dsimp only [joinNullRatioQSeries, num, uinv, rmAugNullRatioQSeries]; rw [map_mul, map_mul]; ring
  let A_big (j) (τ : InfinitePlace F → ℂ) : ℂ := rmAugNullCoords P e n par.r_big (fun w ↦ UpperHalfPlane.ofComplex (τ w)) j
  let A_r (j) (τ : InfinitePlace F → ℂ) : ℂ := rmAugNullCoords P e n r (fun w ↦ UpperHalfPlane.ofComplex (τ w)) j
  let A_ℂ (k : ∀ b : Bool, joinNullIdx MD b) (τ : InfinitePlace F → ℂ) : ℂ := A_big (k false) τ * A_r (k true) τ
  let Gfn (τ : InfinitePlace F → ℂ) : ℂ :=
    ∑ s ∈ Q.support, MD.B.ιO_big (Q.coeff s) * A_ℂ (joinNullBaseIdx MD) τ ^ (Q.totalDegree - s.sum fun _ d ↦ d) *
      ∏ k ∈ s.support, A_ℂ k τ ^ s k
  have hAn (k) (τ₀ : InfinitePlace F → ℂ) (hτ₀ : τ₀ ∈ halfSpaceSet F) : AnalyticAt ℂ (A_ℂ k) τ₀ :=
    (analyticAt_rmAugNullCoords he hn par.hr_big_odd (k false) hτ₀).mul
      (analyticAt_rmAugNullCoords he hn hr (k true) hτ₀)
  have hG_an : AnalyticOnNhd ℂ Gfn (halfSpaceSet F) := fun τ₀ hτ₀ ↦
    (Finset.analyticAt_sum Q.support fun s _ ↦
      ((analyticAt_const (v := MD.B.ιO_big (Q.coeff s))).mul
        ((hAn (joinNullBaseIdx MD) τ₀ hτ₀).pow (Q.totalDegree - s.sum fun _ d ↦ d))).mul
        (Finset.analyticAt_prod s.support fun k _ ↦ (hAn k τ₀ hτ₀).pow (s k))).congr
      (Filter.Eventually.of_forall fun τ ↦ by simp [Gfn])
  let τI : InfinitePlace F → ℂ := fun _ ↦ Complex.I
  have hτI_mem : τI ∈ halfSpaceSet F := fun _ ↦ by simp [τI]
  have hτI_eq : (fun w ↦ UpperHalfPlane.ofComplex (τI w)) = (fun _ ↦ ⟨Complex.I, by simp⟩) :=
    funext fun _ ↦ UpperHalfPlane.ext (by simp [τI, UpperHalfPlane.ofComplex_apply_of_im_pos (by simp : 0 < Complex.I.im)])
  have hτI_big : A_big (Sum.inl 0) τI ≠ 0 := by
    dsimp only [A_big]; rw [hτI_eq]; exact rmAugNullCoords_inl_zero_at_I_ne_zero' he hn par.hr_big_odd
  have hτI_r : A_r (Sum.inl 0) τI ≠ 0 := by
    dsimp only [A_r]; rw [hτI_eq]; exact rmAugNullCoords_inl_zero_at_I_ne_zero' he hn hr
  have hG_ev : ∀ᶠ τ in 𝓝 τI, Gfn τ = 0 := by
    filter_upwards [isOpen_halfSpaceSet.mem_nhds hτI_mem,
      (analyticAt_rmAugNullCoords he hn par.hr_big_odd (Sum.inl 0) hτI_mem).continuousAt.eventually_ne hτI_big,
      (analyticAt_rmAugNullCoords he hn hr (Sum.inl 0) hτI_mem).continuousAt.eventually_ne hτI_r] with τ _ hbig0 hr0
    let τ' : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (τ w)
    have hcb : (rmAugC0Bundle MD.C0_big).IsHomogeneousCoords (MD.C0_big.point τ').left (rmAugNullCoords P e n par.r_big τ') := by
      dsimp only [rmAugC0Bundle]; rw [IsHomogeneousCoords.pull_iff, ← Over.comp_left, MD.C0_big.point_comp_proj]
      exact rmAugNullCoordPoint_isHomogeneousCoords P he hn par.hr_big_odd (by have := par.hr_big3; omega) MD.B.ιO_big τ'
    have hcr : (rmAugC0Bundle MD.C0_r).IsHomogeneousCoords (MD.C0_r.point τ').left (rmAugNullCoords P e n r τ') := by
      dsimp only [rmAugC0Bundle]; rw [IsHomogeneousCoords.pull_iff, ← Over.comp_left, MD.C0_r.point_comp_proj]
      exact rmAugNullCoordPoint_isHomogeneousCoords P he hn hr (by omega) MD.B.ιO_big τ'
    have hcoords : (joinNullBundle C0_j).IsHomogeneousCoords (C0_j.point τ').left (fun k ↦ A_ℂ k τ) := by
      let M_b : (b : Bool) → LineBundle C0_j.scheme.left (joinNullIdx MD b)
        | false => (rmAugC0Bundle MD.C0_big).pull (joinNullProjBig C0_j).left
        | true => (rmAugC0Bundle MD.C0_r).pull (joinNullProjR C0_j).left
      let f_b : (b : Bool) → joinNullIdx MD b → ℂ
        | false => fun j ↦ A_big j τ | true => fun j ↦ A_r j τ
      have hfac : ∀ b : Bool, (M_b b).IsHomogeneousCoords (C0_j.point τ').left (f_b b) := by
        intro b; cases b <;> refine IsHomogeneousCoords.pull_iff.mpr ?_
        · rw [show (C0_j.point τ').left ≫ (joinNullProjBig C0_j).left = (MD.C0_big.point τ').left from
            congrArg Over.Hom.left (C0_j.point_comp_proj τ' false)]; exact hcb
        · rw [show (C0_j.point τ').left ≫ (joinNullProjR C0_j).left = (MD.C0_r.point τ').left from
            congrArg Over.Hom.left (C0_j.point_comp_proj τ' true)]; exact hcr
      convert IsHomogeneousCoords.pi hfac using 1
      · congr 1
      · funext k; rw [Fintype.prod_bool]; exact mul_comm _ _
    have hne0 : A_ℂ (joinNullBaseIdx MD) τ ≠ 0 := mul_ne_zero hbig0 hr0
    have hlands : LandsIn (C0_j.point τ').left (joinNullV0 C0_j) :=
      (hcoords.landsIn_iff_isUnit (joinNullBaseIdx MD)).mpr hne0.isUnit
    have hev := hπ₀ hlands Q
    have hbase : (Spec.preimage ((C0_j.point τ').left ≫ C0_j.scheme.hom)).hom = MD.B.ιO_big := by
      rw [Over.w]; exact congrArg CommRingCat.Hom.hom (Spec.preimage_map (CommRingCat.ofHom MD.B.ιO_big))
    have htr (k) : (joinNullBundle C0_j).transition (joinNullBaseIdx MD) k (.of ℂ) (C0_j.point τ').left =
        A_ℂ k τ * (A_ℂ (joinNullBaseIdx MD) τ)⁻¹ := by
      simpa only [Ring.inverse_eq_inv'] using hcoords.transition_eq_mul_inverse hne0.isUnit k
    rw [RingHom.mem_ker.mp hQ, ← map_zero π₀, hπ₀ hlands 0, map_zero, hbase] at hev
    simp_rw [htr, MvPolynomial.coe_eval₂Hom] at hev
    have hmul := congrArg (A_ℂ (joinNullBaseIdx MD) τ ^ Q.totalDegree * ·) hev.symm
    rwa [mul_zero, clear_denom_eval₂' MD.B.ιO_big (fun k ↦ A_ℂ k τ) _ _ (mul_inv_cancel₀ hne0) Q] at hmul
  have hG_zero : ∀ τ ∈ halfSpaceSet F, Gfn τ = 0 :=
    hG_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isConnected_halfSpaceSet.isPreconnected hτI_mem hG_ev
  let Q_hom : FormalQSeries F par.M_hi_big O_big :=
    ∑ s ∈ Q.support, FormalQSeries.constHom (Q.coeff s) * denom ^ (Q.totalDegree - s.sum fun _ d ↦ d) *
      ∏ k ∈ s.support, num k ^ s k
  have hQ_conv : IsConvergentQSeries (TateCuspData.mapFormalQSeries MD.B.ιO_big Q_hom) 0 := by
    have hnum_c (k) : IsConvergentQSeries (TateCuspData.mapFormalQSeries MD.B.ιO_big (num k))
        (fun τ ↦ rmAugNullCoords P e n par.r_big τ (k false) * rmAugNullCoords P e n r τ (k true)) := by
      dsimp only [num]; rw [map_mul, formalQSeriesOfLe_map, formalQSeriesOfLe_map]
      exact hasSum_formalQSeries_mul
        (isConvergentQSeries_formalQSeriesOfLe hle_big
          (isConvergentQSeries_rmAugNullNum_map he hn par.hr_big_odd MD.B.ιO_big MD.ζ_big MD.hζ_big (k false)))
        (isConvergentQSeries_formalQSeriesOfLe hle_r
          (isConvergentQSeries_rmAugNullNum_map he hn hr MD.B.ιO_big MD.ζ_T_big MD.hζ_T_big (k true)))
    have hconst (a : O_big) : TateCuspData.mapFormalQSeries (M := par.M_hi_big) MD.B.ιO_big
        (FormalQSeries.constHom a) = FormalQSeries.constHom (MD.B.ιO_big a) := by
      classical ext ν; change MD.B.ιO_big (if ν = PosSupport.zero _ then a else 0) =
        if ν = PosSupport.zero _ then MD.B.ιO_big a else 0; split_ifs <;> simp
    have hmap : TateCuspData.mapFormalQSeries MD.B.ιO_big Q_hom =
        ∑ s ∈ Q.support, FormalQSeries.constHom (MD.B.ιO_big (Q.coeff s)) *
          (TateCuspData.mapFormalQSeries MD.B.ιO_big (num (joinNullBaseIdx MD))) ^ (Q.totalDegree - s.sum fun _ d ↦ d) *
          ∏ k ∈ s.support, (TateCuspData.mapFormalQSeries MD.B.ιO_big (num k)) ^ s k := by
      dsimp only [Q_hom, denom, num, joinNullBaseIdx, rmAugNullDenomQSeries, rmAugNullNumQSeries]
      simp [map_sum, map_mul, map_pow, map_prod, hconst]
    have hsum := isConvergentQSeries_sum Q.support (Ffn := fun s τ ↦ MD.B.ιO_big (Q.coeff s) *
        (rmAugNullCoords P e n par.r_big τ (Sum.inl 0) * rmAugNullCoords P e n r τ (Sum.inl 0)) ^
          (Q.totalDegree - s.sum fun _ d ↦ d) *
        ∏ k ∈ s.support, (rmAugNullCoords P e n par.r_big τ (k false) * rmAugNullCoords P e n r τ (k true)) ^ s k)
      fun s _ ↦ hasSum_formalQSeries_mul (hasSum_formalQSeries_mul (isConvergentQSeries_constHom _)
        ((hnum_c (joinNullBaseIdx MD)).pow _)) (isConvergentQSeries_prod s.support fun k _ ↦ (hnum_c k).pow _)
    have hfn0 : (fun τ ↦ ∑ s ∈ Q.support, MD.B.ιO_big (Q.coeff s) *
        (rmAugNullCoords P e n par.r_big τ (Sum.inl 0) * rmAugNullCoords P e n r τ (Sum.inl 0)) ^
          (Q.totalDegree - s.sum fun _ d ↦ d) *
        ∏ k ∈ s.support, (rmAugNullCoords P e n par.r_big τ (k false) * rmAugNullCoords P e n r τ (k true)) ^ s k) = 0 :=
      funext fun τ ↦ by
        have hτ_eq : (fun w ↦ UpperHalfPlane.ofComplex (τ w : ℂ)) = τ :=
          funext fun w ↦ UpperHalfPlane.ext (by simp [UpperHalfPlane.ofComplex_apply_of_im_pos (τ w).im_pos])
        simpa only [Gfn, A_ℂ, A_big, A_r, joinNullBaseIdx, hτ_eq, Pi.zero_apply] using
          hG_zero (fun w ↦ (τ w : ℂ)) (fun w ↦ (τ w).im_pos)
    rwa [← hmap, hfn0] at hsum
  have hQ0 : Q_hom = 0 := FormalQSeries.ext (funext fun ν ↦ MD.B.hιO_big_inj
    ((congrArg (fun f : FormalQSeries F _ ℂ ↦ f.coeff ν)
      (formalQSeries_eq_zero_of_isConvergentQSeries_zero hQ_conv)).trans (map_zero _).symm))
  rw [show joinNullRatioQSeries MD = fun k ↦ num k * uinv from funext hrat]
  have h2 : uinv ^ Q.totalDegree * denom ^ Q.totalDegree = 1 := by rw [← mul_pow, mul_comm uinv denom, huuinv, one_pow]
  calc MvPolynomial.eval₂ FormalQSeries.constHom (fun k ↦ num k * uinv) Q
      = (uinv ^ Q.totalDegree * denom ^ Q.totalDegree) * MvPolynomial.eval₂ FormalQSeries.constHom (fun k ↦ num k * uinv) Q := by
        rw [h2, one_mul]
    _ = uinv ^ Q.totalDegree * (denom ^ Q.totalDegree * MvPolynomial.eval₂ FormalQSeries.constHom (fun k ↦ num k * uinv) Q) :=
        mul_assoc _ _ _
    _ = 0 := by rw [(clear_denom_eval₂' FormalQSeries.constHom num denom uinv huuinv Q).trans hQ0, mul_zero]

/-- `q`-expansion homomorphism `Γ(C0_join, V₀_join) →+* FormalQSeries F par.M_hi_big O_big`. -/
def joinNullChartToFormalQSeries {MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T}
    (C0_j : RMJoinNullClosure MD) : Γ(C0_j.scheme.left, joinNullV0 C0_j) →+* FormalQSeries F par.M_hi_big (JoinOBig MD) :=
  let _ : Fintype (RMLevelIndex P e (par.r_big * par.r_big * n)) := MD.instFin_big
  let _ : ∀ b : Bool, Finite (joinNullIdx MD b) := fun b ↦ by cases b <;> dsimp [joinNullIdx] <;> infer_instance
  let hch := Classical.choose_spec ((isProjEmbedding_joinNullBundle C0_j).exists_affine_chart (joinNullBaseIdx MD))
  let hπ₀ := Classical.choose_spec hch
  affineChartQSeriesHom (Classical.choose hch) hπ₀.1 (joinNullRatioQSeries MD)
    fun _ hQ ↦ eval₂_joinNullRatio_eq_zero_of_vanish C0_j hπ₀.2.2 hQ

end JoinNullChart
end Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
