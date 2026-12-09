module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.HigherLevelJoinChart
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.ThetaNormDivisionSystem
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

/-!
# Properties of the Joint Higher-Level Chart `C0_join` (`M2b`)

Proves for `C0_j : RMJoinNullClosure MD`:
1. `joinNullChart_prod_X`: Segre generator identity on `V₀_join`.
2. `joinNullChartToFormalQSeries_comp_big` and `_comp_r`: projection compatibility.
3. `joinNullChart_span`: `Γ(C0_j, V₀_join)` is spanned as a `Γ(MD.C0_r, V₀_r)`-module by
   `Set.range (q0_big.left.appLE ...)`.
4. `exists_join_thetaHigherLevelSum`: every `thetaHigherLevelSum par (JoinOBig MD) MD.ζ_big j`
   lifts to `Γ(C0_j, V₀_join)`.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsLocalRing Limits NumberField Over
open TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open Lib.HilbertModularForms.Geometry.Engine.BaseChange
open New New.LineBundle New.ProjSpace New.Variety New.Variety.ThetaNull
open scoped nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts

section JoinNullProps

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

private lemma ofSection_fromSpec_eq {X : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U) (s : Γ(X, U)) :
    PointFn.ofSection s Γ(X, U) hU.fromSpec = s := by
  have h1 : PointFn.ofSection s Γ(X, U) (Spec.map (𝟙 Γ(X, U)) ≫ hU.fromSpec) = s := by
    simp only [PointFn.ofSection_map_fromSpec, CommRingCat.hom_id, RingHom.id_apply]
  simpa [Spec.map_id] using h1

private lemma section_eq_of_fromSpec {X : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U)
    {s₁ s₂ : Γ(X, U)}
    (h : PointFn.ofSection s₁ Γ(X, U) hU.fromSpec = PointFn.ofSection s₂ Γ(X, U) hU.fromSpec) :
    s₁ = s₂ := by
  rwa [ofSection_fromSpec_eq, ofSection_fromSpec_eq] at h

private lemma landsIn_fromSpec_id {X : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U) :
    LandsIn hU.fromSpec U := by
  simpa [Spec.map_id] using landsIn_fromSpec hU (𝟙 _)

private lemma fromSpec_landsIn_preimage {X Y : Scheme.{0}} {f : X ⟶ Y}
    {U : X.Opens} {V : Y.Opens} (hU : IsAffineOpen U) (hle : U ≤ f ⁻¹ᵁ V) :
    LandsIn (hU.fromSpec ≫ f) V := by
  rw [← landsIn_preimage]; exact (landsIn_fromSpec_id hU).mono hle

private lemma ofSection_appLE_fromSpec {X Y : Scheme.{0}} (f : X ⟶ Y)
    {U : X.Opens} {V : Y.Opens} (hU : IsAffineOpen U) (hle : U ≤ f ⁻¹ᵁ V) (s : Γ(Y, V)) :
    PointFn.ofSection (f.appLE V U hle s) Γ(X, U) hU.fromSpec =
      PointFn.ofSection s Γ(X, U) (hU.fromSpec ≫ f) :=
  PointFn.ofSection_appLE (p := f) hle s (landsIn_fromSpec_id hU)

/-- Canonical chart presentation `π₀` for `joinNullV0 C0_j`. -/
def joinNullChartPresentation {MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T}
    (C0_j : RMJoinNullClosure MD) :
    MvPolynomial (∀ b : Bool, joinNullIdx MD b) (CommRingCat.of (JoinOBig MD)) →+*
      Γ(C0_j.scheme.left, joinNullV0 C0_j) :=
  let _ : Fintype (RMLevelIndex P e (par.r_big * par.r_big * n)) := MD.instFin_big
  let _ : ∀ b : Bool, Finite (joinNullIdx MD b) := fun b ↦ by cases b <;> dsimp [joinNullIdx] <;> infer_instance
  Classical.choose (Classical.choose_spec
    ((isProjEmbedding_joinNullBundle C0_j).exists_affine_chart (joinNullBaseIdx MD)))

theorem joinNullChartPresentation_surj {MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T}
    (C0_j : RMJoinNullClosure MD) : Function.Surjective (joinNullChartPresentation C0_j) :=
  let _ : Fintype (RMLevelIndex P e (par.r_big * par.r_big * n)) := MD.instFin_big
  let _ : ∀ b : Bool, Finite (joinNullIdx MD b) := fun b ↦ by cases b <;> dsimp [joinNullIdx] <;> infer_instance
  (Classical.choose_spec (Classical.choose_spec
    ((isProjEmbedding_joinNullBundle C0_j).exists_affine_chart (joinNullBaseIdx MD)))).1

theorem joinNullChartPresentation_eval {MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T}
    (C0_j : RMJoinNullClosure MD) {A : CommRingCat} {t : Spec A ⟶ C0_j.scheme.left}
    (ht : LandsIn t (joinNullV0 C0_j)) (Q : MvPolynomial (∀ b : Bool, joinNullIdx MD b) (JoinOBig MD)) :
    PointFn.ofSection (joinNullChartPresentation C0_j Q) A t =
      MvPolynomial.eval₂Hom (Spec.preimage (t ≫ C0_j.scheme.hom)).hom
        (fun k ↦ (joinNullBundle C0_j).transition (joinNullBaseIdx MD) k A t) Q :=
  let _ : Fintype (RMLevelIndex P e (par.r_big * par.r_big * n)) := MD.instFin_big
  let _ : ∀ b : Bool, Finite (joinNullIdx MD b) := fun b ↦ by cases b <;> dsimp [joinNullIdx] <;> infer_instance
  (Classical.choose_spec (Classical.choose_spec
    ((isProjEmbedding_joinNullBundle C0_j).exists_affine_chart (joinNullBaseIdx MD)))).2.2 ht Q

theorem joinNullChartToFormalQSeries_apply_X {MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T}
    (C0_j : RMJoinNullClosure MD) (k : ∀ b : Bool, joinNullIdx MD b) :
    joinNullChartToFormalQSeries C0_j (joinNullChartPresentation C0_j (MvPolynomial.X k)) =
      joinNullRatioQSeries MD k :=
  (affineChartQSeriesHom_apply _ _ _ _ (MvPolynomial.X k)).trans (MvPolynomial.eval₂_X _ _ _)

theorem joinNullChartToFormalQSeries_apply_C {MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T}
    (C0_j : RMJoinNullClosure MD) (a : JoinOBig MD) :
    joinNullChartToFormalQSeries C0_j (joinNullChartPresentation C0_j (MvPolynomial.C a)) =
      FormalQSeries.constHom a :=
  (affineChartQSeriesHom_apply _ _ _ _ (MvPolynomial.C a)).trans (MvPolynomial.eval₂_C _ _ _)

/-- Canonical chart presentation for `V₀` of any `C0 : RMAugNullClosure`. -/
def rmAugC0ChartPres {r' : ℕ} {hr' : Odd r'} {hr1' : 1 < r'} {O : Type} [CommRing O] {ιO : O →+* ℂ}
    (C0 : RMAugNullClosure P he hn hr' hr1' ιO) :
    MvPolynomial (RMLevelIndex P e (r' * r' * n) ⊕ Unit) O →+*
      Γ(C0.scheme.left, (rmAugC0Bundle C0).opens (Sum.inl 0)) :=
  let _ : Finite (RMLevelIndex P e (r' * r' * n)) :=
    finite_rmLevelIndex P he (mul_ne_zero (mul_ne_zero hr'.pos.ne' hr'.pos.ne') hn.pos.ne')
  Classical.choose (Classical.choose_spec ((isProjEmbedding_rmAugC0Bundle C0).exists_affine_chart (Sum.inl 0)))

theorem rmAugC0ChartPres_surj {r' : ℕ} {hr' : Odd r'} {hr1' : 1 < r'} {O : Type} [CommRing O] {ιO : O →+* ℂ}
    (C0 : RMAugNullClosure P he hn hr' hr1' ιO) : Function.Surjective (rmAugC0ChartPres C0) :=
  let _ : Finite (RMLevelIndex P e (r' * r' * n)) :=
    finite_rmLevelIndex P he (mul_ne_zero (mul_ne_zero hr'.pos.ne' hr'.pos.ne') hn.pos.ne')
  (Classical.choose_spec (Classical.choose_spec
    ((isProjEmbedding_rmAugC0Bundle C0).exists_affine_chart (Sum.inl 0)))).1

theorem rmAugC0ChartPres_eval {r' : ℕ} {hr' : Odd r'} {hr1' : 1 < r'} {O : Type} [CommRing O] {ιO : O →+* ℂ}
    (C0 : RMAugNullClosure P he hn hr' hr1' ιO) {A : CommRingCat} {t : Spec A ⟶ C0.scheme.left}
    (ht : LandsIn t ((rmAugC0Bundle C0).opens (Sum.inl 0)))
    (Q : MvPolynomial (RMLevelIndex P e (r' * r' * n) ⊕ Unit) O) :
    PointFn.ofSection (rmAugC0ChartPres C0 Q) A t =
      MvPolynomial.eval₂Hom (Spec.preimage (t ≫ C0.scheme.hom)).hom
        (fun j ↦ (rmAugC0Bundle C0).transition (Sum.inl 0) j A t) Q :=
  let _ : Finite (RMLevelIndex P e (r' * r' * n)) :=
    finite_rmLevelIndex P he (mul_ne_zero (mul_ne_zero hr'.pos.ne' hr'.pos.ne') hn.pos.ne')
  (Classical.choose_spec (Classical.choose_spec
    ((isProjEmbedding_rmAugC0Bundle C0).exists_affine_chart (Sum.inl 0)))).2.2 ht Q

theorem rmAugC0ChartPres_X_zero {r' : ℕ} {hr' : Odd r'} {hr1' : 1 < r'} {O : Type} [CommRing O] {ιO : O →+* ℂ}
    (C0 : RMAugNullClosure P he hn hr' hr1' ιO) : rmAugC0ChartPres C0 (MvPolynomial.X (Sum.inl 0)) = 1 := by
  let _ : Finite (RMLevelIndex P e (r' * r' * n)) :=
    finite_rmLevelIndex P he (mul_ne_zero (mul_ne_zero hr'.pos.ne' hr'.pos.ne') hn.pos.ne')
  let hU := Classical.choose ((isProjEmbedding_rmAugC0Bundle C0).exists_affine_chart (Sum.inl 0))
  have hlands := landsIn_fromSpec_id hU
  refine section_eq_of_fromSpec hU ?_
  rw [rmAugC0ChartPres_eval C0 hlands (MvPolynomial.X (Sum.inl 0)), MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂_X, (rmAugC0Bundle C0).transition_self _ _ _ hlands, ofSection_fromSpec_eq]

theorem rmAugNullChartToFormalRingQ0_apply_X {r' : ℕ} {hr' : Odd r'} {hr1' : 1 < r'} {O : Type} [CommRing O]
    {ιO : O →+* ℂ} (hιO : Function.Injective ιO) (ζ : Oˣ) (hζ : ιO ζ = zetaLevelComplex P e n r')
    (C0 : RMAugNullClosure P he hn hr' hr1' ιO) (j : RMLevelIndex P e (r' * r' * n) ⊕ Unit) :
    (rmAugNullChartToFormalRingQ0 hιO ζ hζ C0 (rmAugC0ChartPres C0 (MvPolynomial.X j))).1 =
      rmAugNullRatioQSeries P he hn hr' j ζ :=
  (affineChartQSeriesHom_apply _ _ _ _ (MvPolynomial.X j)).trans (MvPolynomial.eval₂_X _ _ _)

theorem rmAugNullChartToFormalRingQ0_apply_C {r' : ℕ} {hr' : Odd r'} {hr1' : 1 < r'} {O : Type} [CommRing O]
    {ιO : O →+* ℂ} (hιO : Function.Injective ιO) (ζ : Oˣ) (hζ : ιO ζ = zetaLevelComplex P e n r')
    (C0 : RMAugNullClosure P he hn hr' hr1' ιO) (a : O) :
    (rmAugNullChartToFormalRingQ0 hιO ζ hζ C0 (rmAugC0ChartPres C0 (MvPolynomial.C a))).1 =
      FormalQSeries.constHom a :=
  (affineChartQSeriesHom_apply _ _ _ _ (MvPolynomial.C a)).trans (MvPolynomial.eval₂_C _ _ _)

/-- Factor Segre generator `π₀_join(X k)` as product of pullbacks of `π₀_big(X (k false))` and `π₀_r(X (k true))`. -/
theorem joinNullChart_prod_X {MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T}
    (C0_j : RMJoinNullClosure MD) (k : ∀ b : Bool, joinNullIdx MD b) :
    joinNullChartPresentation C0_j (MvPolynomial.X k) =
      (joinNullProjBig C0_j).left.appLE _ _ (joinNullV0_le_big C0_j) (rmAugC0ChartPres MD.C0_big (MvPolynomial.X (k false))) *
      (joinNullProjR C0_j).left.appLE _ _ (joinNullV0_le_r C0_j) (rmAugC0ChartPres MD.C0_r (MvPolynomial.X (k true))) := by
  let hU := isAffineOpen_joinNullV0 C0_j
  let jb : RMLevelIndex P e (par.r_big * par.r_big * n) ⊕ Unit := k false
  let jr : RMLevelIndex P e (r * r * n) ⊕ Unit := k true
  rw [← ofSection_fromSpec_eq hU (joinNullChartPresentation C0_j (MvPolynomial.X k)),
    ← ofSection_fromSpec_eq hU ((joinNullProjBig C0_j).left.appLE _ _ (joinNullV0_le_big C0_j) (rmAugC0ChartPres MD.C0_big (MvPolynomial.X jb))),
    ← ofSection_fromSpec_eq hU ((joinNullProjR C0_j).left.appLE _ _ (joinNullV0_le_r C0_j) (rmAugC0ChartPres MD.C0_r (MvPolynomial.X jr))),
    ofSection_appLE_fromSpec, ofSection_appLE_fromSpec,
    joinNullChartPresentation_eval C0_j (landsIn_fromSpec_id hU),
    rmAugC0ChartPres_eval MD.C0_big (fromSpec_landsIn_preimage hU (joinNullV0_le_big C0_j)),
    rmAugC0ChartPres_eval MD.C0_r (fromSpec_landsIn_preimage hU (joinNullV0_le_r C0_j))]
  simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
  let M_b : (b : Bool) → LineBundle C0_j.scheme.left (joinNullIdx MD b)
    | false => (rmAugC0Bundle MD.C0_big).pull (joinNullProjBig C0_j).left
    | true => (rmAugC0Bundle MD.C0_r).pull (joinNullProjR C0_j).left
  change (LineBundle.pi M_b).transition (joinNullBaseIdx MD) k Γ(C0_j.scheme.left, joinNullV0 C0_j) hU.fromSpec = _
  rw [LineBundle.pi_transition]
  have hpb : (∏ a : Bool, (M_b a).transition (joinNullBaseIdx MD a) (k a)) =
      (M_b true).transition (joinNullBaseIdx MD true) (k true) *
      (M_b false).transition (joinNullBaseIdx MD false) (k false) := Fintype.prod_bool _
  change (∏ a : Bool, (M_b a).transition (joinNullBaseIdx MD a) (k a)) Γ(C0_j.scheme.left, joinNullV0 C0_j) hU.fromSpec = _
  rw [hpb]; exact mul_comm _ _

theorem joinNullChart_C_eq_big {MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T}
    (C0_j : RMJoinNullClosure MD) (a : JoinOBig MD) :
    joinNullChartPresentation C0_j (MvPolynomial.C a) =
      (joinNullProjBig C0_j).left.appLE _ _ (joinNullV0_le_big C0_j) (rmAugC0ChartPres MD.C0_big (MvPolynomial.C a)) := by
  let hU := isAffineOpen_joinNullV0 C0_j
  refine section_eq_of_fromSpec hU ?_
  rw [ofSection_appLE_fromSpec, joinNullChartPresentation_eval C0_j (landsIn_fromSpec_id hU),
    rmAugC0ChartPres_eval MD.C0_big (fromSpec_landsIn_preimage hU (joinNullV0_le_big C0_j))]
  simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
  rw [Category.assoc, Over.w (joinNullProjBig C0_j)]

theorem joinNullChart_C_eq_r {MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T}
    (C0_j : RMJoinNullClosure MD) (a : JoinOBig MD) :
    joinNullChartPresentation C0_j (MvPolynomial.C a) =
      (joinNullProjR C0_j).left.appLE _ _ (joinNullV0_le_r C0_j) (rmAugC0ChartPres MD.C0_r (MvPolynomial.C a)) := by
  let hU := isAffineOpen_joinNullV0 C0_j
  refine section_eq_of_fromSpec hU ?_
  rw [ofSection_appLE_fromSpec, joinNullChartPresentation_eval C0_j (landsIn_fromSpec_id hU),
    rmAugC0ChartPres_eval MD.C0_r (fromSpec_landsIn_preimage hU (joinNullV0_le_r C0_j))]
  simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
  rw [Category.assoc, Over.w (joinNullProjR C0_j)]

private lemma formalQSeriesOfLe_constHom {M₁ M₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hle : (M₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ M₂) {R : Type*} [CommRing R] (a : R) :
    formalQSeriesOfLe hle R (FormalQSeries.constHom a) = FormalQSeries.constHom a := by
  classical
  ext ν
  change (if h : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) then
      if (⟨ν.1, h, ν.2.2⟩ : PosSupport M₁) = PosSupport.zero M₁ then a else 0 else 0) =
    if ν = PosSupport.zero M₂ then a else 0
  by_cases h0 : ν = PosSupport.zero M₂
  · subst h0
    have hm : (PosSupport.zero M₂).1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) := FractionalIdeal.zero_mem _
    have hz : (⟨(PosSupport.zero M₂).1, hm, (PosSupport.zero M₂).2.2⟩ : PosSupport M₁) = PosSupport.zero M₁ := Subtype.ext rfl
    rw [dite_eq_left hm, ite_eq_left hz, ite_eq_left rfl]
  · rw [ite_eq_right h0]
    by_cases hm : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F)
    · have hne : (⟨ν.1, hm, ν.2.2⟩ : PosSupport M₁) ≠ PosSupport.zero M₁ := fun h ↦
        h0 (Subtype.ext (congrArg (fun x : PosSupport M₁ ↦ x.1) h))
      rw [dite_eq_left hm, ite_eq_right hne]
    · rw [dite_eq_right hm]

theorem joinNullChartToFormalQSeries_comp_big
    {MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T}
    (C0_j : RMJoinNullClosure MD)
    (x : Γ(MD.C0_big.scheme.left, (rmAugC0Bundle MD.C0_big).opens (Sum.inl 0))) :
    let _ := MD.instNeZero_Mbig
    joinNullChartToFormalQSeries C0_j ((joinNullProjBig C0_j).left.appLE _ _ (joinNullV0_le_big C0_j) x) =
      formalQSeriesOfLe (le_sup_left : (rmAugQLattice P he hn par.hr_big_odd : FractionalIdeal (𝓞 F)⁰ F) ≤ par.M_hi_big) _
        (rmAugNullChartToFormalRingQ0 MD.B.hιO_big_inj MD.ζ_big MD.hζ_big MD.C0_big x).1 := by
  intro _
  obtain ⟨Q, rfl⟩ := rmAugC0ChartPres_surj MD.C0_big x
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [← joinNullChart_C_eq_big C0_j a, joinNullChartToFormalQSeries_apply_C,
      rmAugNullChartToFormalRingQ0_apply_C]
    exact (formalQSeriesOfLe_constHom (le_sup_left : (rmAugQLattice P he hn par.hr_big_odd : FractionalIdeal (𝓞 F)⁰ F) ≤ par.M_hi_big) a).symm
  | add p q hp hq => simp only [map_add, Subring.coe_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, map_mul, hp, map_mul, Subring.coe_mul, map_mul]
    congr 1
    let k : ∀ b : Bool, joinNullIdx MD b | false => j | true => Sum.inl 0
    have hprod := joinNullChart_prod_X C0_j k
    dsimp only [k] at hprod; rw [rmAugC0ChartPres_X_zero MD.C0_r, map_one, mul_one] at hprod
    rw [← hprod, joinNullChartToFormalQSeries_apply_X, rmAugNullChartToFormalRingQ0_apply_X]
    dsimp only [joinNullRatioQSeries, k]; rw [rmAugNullRatioQSeries_inl_zero, map_one, mul_one]

theorem joinNullChartToFormalQSeries_comp_r
    {MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T}
    (C0_j : RMJoinNullClosure MD)
    (x : Γ(MD.C0_r.scheme.left, (rmAugC0Bundle MD.C0_r).opens (Sum.inl 0))) :
    let _ := MD.instNeZero_Mbig
    joinNullChartToFormalQSeries C0_j ((joinNullProjR C0_j).left.appLE _ _ (joinNullV0_le_r C0_j) x) =
      formalQSeriesOfLe (hle_aug_r_big (he := he) (hn := hn) (hr := hr) (par := par)) _
        (rmAugNullChartToFormalRingQ0 MD.B.hιO_big_inj MD.ζ_T_big MD.hζ_T_big MD.C0_r x).1 := by
  intro _
  obtain ⟨Q, rfl⟩ := rmAugC0ChartPres_surj MD.C0_r x
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [← joinNullChart_C_eq_r C0_j a, joinNullChartToFormalQSeries_apply_C,
      rmAugNullChartToFormalRingQ0_apply_C]
    exact (formalQSeriesOfLe_constHom (hle_aug_r_big (he := he) (hn := hn) (hr := hr) (par := par)) a).symm
  | add p q hp hq => simp only [map_add, Subring.coe_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, map_mul, hp, map_mul, Subring.coe_mul, map_mul]
    congr 1
    let k : ∀ b : Bool, joinNullIdx MD b | false => Sum.inl 0 | true => j
    have hprod := joinNullChart_prod_X C0_j k
    dsimp only [k] at hprod; rw [rmAugC0ChartPres_X_zero MD.C0_big, map_one, one_mul] at hprod
    rw [← hprod, joinNullChartToFormalQSeries_apply_X, rmAugNullChartToFormalRingQ0_apply_X]
    dsimp only [joinNullRatioQSeries, k]; rw [rmAugNullRatioQSeries_inl_zero, map_one, one_mul]

/-- `Γ(C0_j, V₀_join)` is spanned as a `Γ(MD.C0_r, V₀_r)`-module by the image of `Γ(MD.C0_big, V₀_big)`. -/
theorem joinNullChart_span {MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T}
    (C0_j : RMJoinNullClosure MD) :
    let φ_r := ((joinNullProjR C0_j).left.appLE _ _ (joinNullV0_le_r C0_j)).hom
    let φ_big := ((joinNullProjBig C0_j).left.appLE _ _ (joinNullV0_le_big C0_j)).hom
    let _ : Algebra Γ(MD.C0_r.scheme.left, (rmAugC0Bundle MD.C0_r).opens (Sum.inl 0))
        Γ(C0_j.scheme.left, joinNullV0 C0_j) := φ_r.toAlgebra
    Submodule.span Γ(MD.C0_r.scheme.left, (rmAugC0Bundle MD.C0_r).opens (Sum.inl 0))
      (Set.range φ_big) = ⊤ := by
  intro φ_r φ_big _
  suffices hQ : ∀ Q, joinNullChartPresentation C0_j Q ∈
      Submodule.span Γ(MD.C0_r.scheme.left, (rmAugC0Bundle MD.C0_r).opens (Sum.inl 0)) (Set.range φ_big) by
    rw [eq_top_iff]; intro y _; obtain ⟨Q, rfl⟩ := joinNullChartPresentation_surj C0_j y; exact hQ Q
  intro Q
  induction Q using MvPolynomial.induction_on with
  | C a => rw [joinNullChart_C_eq_big C0_j a]; exact Submodule.subset_span ⟨_, rfl⟩
  | add p q hp hq => rw [map_add]; exact Submodule.add_mem _ hp hq
  | mul_X p k hp =>
    rw [map_mul, joinNullChart_prod_X C0_j k]
    let xb := rmAugC0ChartPres MD.C0_big (MvPolynomial.X (k false))
    let xr := rmAugC0ChartPres MD.C0_r (MvPolynomial.X (k true))
    change joinNullChartPresentation C0_j p * (φ_big xb * φ_r xr) ∈ _
    refine Submodule.span_induction (p := fun z _ ↦ z * (φ_big xb * φ_r xr) ∈
      Submodule.span Γ(MD.C0_r.scheme.left, (rmAugC0Bundle MD.C0_r).opens (Sum.inl 0)) (Set.range φ_big))
      (fun z hz ↦ ?_) (by simp)
      (fun _ _ _ _ h1 h2 ↦ by rw [add_mul]; exact Submodule.add_mem _ h1 h2)
      (fun r' z _ hz ↦ by
        change φ_r r' * z * (φ_big xb * φ_r xr) ∈ _
        rw [mul_assoc (φ_r r') z]
        exact Submodule.smul_mem _ r' hz) hp
    obtain ⟨b, rfl⟩ := hz
    have hsm : φ_big b * (φ_big xb * φ_r xr) = xr • φ_big (b * xb) := by
      change φ_big b * (φ_big xb * φ_r xr) = φ_r xr * φ_big (b * xb); rw [map_mul]; ring
    rw [hsm]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- Every higher-level theta orbit sum `thetaHigherLevelSum par (JoinOBig MD) MD.ζ_big j`
lifts to `Γ(C0_j, joinNullV0 C0_j)`. -/
theorem exists_join_thetaHigherLevelSum
    {MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T}
    (C0_j : RMJoinNullClosure MD) (j : Fin par.K) :
    ∃ x : Γ(C0_j.scheme.left, joinNullV0 C0_j),
      joinNullChartToFormalQSeries C0_j x =
        (thetaHigherLevelSum par (JoinOBig MD) MD.ζ_big j).1.1 := by
  let _ := MD.instNeZero_Mbig
  let _ : Fintype (congUnitSubgroup (F := F) par.C_odd ⧸ shiftUnitStab par.C_odd par.M₁ (par.a j)) :=
    shiftQuotFintype par j
  let y_big : Γ(MD.C0_big.scheme.left, (rmAugC0Bundle MD.C0_big).opens (Sum.inl 0)) :=
    ∑ q : congUnitSubgroup (F := F) par.C_odd ⧸ shiftUnitStab par.C_odd par.M₁ (par.a j),
      rmAugC0ChartPres MD.C0_big (MvPolynomial.X (Sum.inl (shiftLevelIndex P he hn par.hr_big_odd (par.a j)
        (par.ha_tot j) (par.hdiv j) (Quotient.out q).1)))
  refine ⟨(joinNullProjBig C0_j).left.appLE _ _ (joinNullV0_le_big C0_j) y_big, ?_⟩
  have hθ_eq : (thetaHigherLevelSum par (JoinOBig MD) MD.ζ_big j).1.1 =
      formalQSeriesOfLe (le_sup_left : (rmAugQLattice P he hn par.hr_big_odd : FractionalIdeal (𝓞 F)⁰ F) ≤ par.M_hi_big)
        (JoinOBig MD) (∑ q : congUnitSubgroup (F := F) par.C_odd ⧸ shiftUnitStab par.C_odd par.M₁ (par.a j),
          rmAugNullRatioQSeries P he hn par.hr_big_odd (Sum.inl (shiftLevelIndex P he hn par.hr_big_odd
            (par.a j) (par.ha_tot j) (par.hdiv j) (Quotient.out q).1)) MD.ζ_big) := rfl
  rw [joinNullChartToFormalQSeries_comp_big, hθ_eq]
  congr 1
  dsimp only [y_big]
  rw [map_sum]
  change (FormalRingQ0 _ _ _ _).subtype (∑ x, _) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun q _ ↦
    rmAugNullChartToFormalRingQ0_apply_X MD.B.hιO_big_inj MD.ζ_big MD.hζ_big MD.C0_big _

end JoinNullProps
end Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
