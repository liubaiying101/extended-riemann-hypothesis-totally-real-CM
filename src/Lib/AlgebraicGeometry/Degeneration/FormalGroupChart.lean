module

public import Lib.AlgebraicGeometry.Degeneration.FormalGroupLogBase
public import Lib.AlgebraicGeometry.Degeneration.SubmersiveHenselLift
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Basic
import Lib.AlgebraicGeometry.Degeneration.FormalGroupChartBase
import Lib.AlgebraicGeometry.Degeneration.FormalGroupLog
import Lib.AlgebraicGeometry.Degeneration.SubmersiveHensel
import Mathlib.Tactic.TypeStar

/-!
# Analytic Formal Group Law, Log, and Exp for Smooth Commutative Group Charts

* `formalGroupSeriesOfMul`: extracts centered power series `F_i ∈ K[[X, Y]]` from `μ_poly`.
* `exists_commFormalGroupLaw_of_polydiscMul`: builds `F : CommFormalGroupLaw K g` with positive
  restrictedness radius from a smooth group chart multiplication `μ_poly`.
* `exists_analytic_groupChart_log_exp`: invokes `FormalGroupLog` (`[CharZero K]`) to produce
  mutually inverse `logChart` / `expChart` intertwining algebraic group multiplication with `+`
  over every complete ultrametric Banach `K`-algebra `B`.
-/

@[expose] public section
noncomputable section

namespace Lib.AlgebraicGeometry.Degeneration

open MvPowerSeries TauCeti.MvPowerSeries

section GroupChart

/-- Coordinates `F_i ∈ K[[X, Y]]` centered at `0` induced by `μ_poly : S →ₐ[K] B₁`. -/
def formalGroupSeriesOfMul {K S : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CommRing S] [Algebra K S] {g m : ℕ} (C : StandardSmoothChart K S g m)
    (e : S →ₐ[K] K) {r₁ : ℝ}
    (μ_poly : S →ₐ[K] IsRestricted.subring (R := K) (fun _ : Fin (g + g) ↦ r₁)) :
    Fin g → MvPowerSeries (Fin g ⊕ Fin g) K :=
  fun i ↦ MvPowerSeries.rename finSumFinEquiv.symm
    ((μ_poly (C.evalHom (.X (.inl i))) : MvPowerSeries (Fin (g + g)) K) -
      MvPowerSeries.C (e (C.evalHom (.X (.inl i)))))

/-- Extract a restricted `CommFormalGroupLaw K g` directly from `μ_poly` satisfying unit,
commutativity, and associativity on polydiscs. -/
theorem exists_commFormalGroupLaw_of_polydiscMul
    {K S : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CommRing S] [Algebra K S] {g m : ℕ} (C : StandardSmoothChart K S g m)
    (e : S →ₐ[K] K) {r₁ : ℝ} (_hr₁ : 0 < r₁) [Fact (0 < r₁)]
    (μ_poly : S →ₐ[K] IsRestricted.subring (R := K) (fun _ : Fin (g + g) ↦ r₁))
    (_h_cc : ∀ i : Fin g, constantCoeff (formalGroupSeriesOfMul C e μ_poly i) = 0)
    (h_zero_left : ∀ i : Fin g, (formalGroupSeriesOfMul C e μ_poly i).subst
      (Sum.elim (0 : Fin g → MvPowerSeries (Fin g) K) (fun j ↦ MvPowerSeries.X j)) = MvPowerSeries.X i)
    (h_zero_right : ∀ i : Fin g, (formalGroupSeriesOfMul C e μ_poly i).subst
      (Sum.elim (fun j ↦ MvPowerSeries.X j) (0 : Fin g → MvPowerSeries (Fin g) K)) = MvPowerSeries.X i)
    (h_comm : ∀ i : Fin g, (formalGroupSeriesOfMul C e μ_poly i).subst
      (Sum.elim (fun j ↦ MvPowerSeries.X (Sum.inr j)) (fun j ↦ MvPowerSeries.X (Sum.inl j))) =
        formalGroupSeriesOfMul C e μ_poly i)
    (h_assoc : ∀ i : Fin g,
      (formalGroupSeriesOfMul C e μ_poly i).subst
        (Sum.elim (fun j ↦ (formalGroupSeriesOfMul C e μ_poly j).subst
          (Sum.elim (fun k ↦ (MvPowerSeries.X (Sum.inl k) : MvPowerSeries (Fin g ⊕ (Fin g ⊕ Fin g)) K))
            (fun k ↦ MvPowerSeries.X (Sum.inr (Sum.inl k)))))
          (fun j ↦ MvPowerSeries.X (Sum.inr (Sum.inr j)))) =
      (formalGroupSeriesOfMul C e μ_poly i).subst
        (Sum.elim (fun j ↦ (MvPowerSeries.X (Sum.inl j) : MvPowerSeries (Fin g ⊕ (Fin g ⊕ Fin g)) K))
          (fun j ↦ (formalGroupSeriesOfMul C e μ_poly j).subst
            (Sum.elim (fun k ↦ MvPowerSeries.X (Sum.inr (Sum.inl k)))
              (fun k ↦ MvPowerSeries.X (Sum.inr (Sum.inr k))))))) :
    ∃ F : CommFormalGroupLaw K g,
      (∀ i, F.toFun i = formalGroupSeriesOfMul C e μ_poly i) ∧
      (∀ i, IsRestricted (fun _ ↦ r₁) (F.toFun i)) := by
  refine ⟨⟨formalGroupSeriesOfMul C e μ_poly, h_zero_left, h_zero_right, h_comm, h_assoc⟩,
    fun _ ↦ rfl, fun i ↦ ?_⟩
  have hsub : IsRestricted (fun _ : Fin (g + g) ↦ r₁)
      ((μ_poly (C.evalHom (.X (.inl i))) : MvPowerSeries (Fin (g + g)) K) -
        MvPowerSeries.C (e (C.evalHom (.X (.inl i))))) :=
    (μ_poly (C.evalHom (.X (.inl i)))).property.sub (isRestricted_C _ _)
  dsimp only [formalGroupSeriesOfMul]
  exact (isRestricted_renameEquiv_iff finSumFinEquiv.symm).mpr hsub

/-- **Analytic Logarithm and Exponential on a Smooth Commutative Group Chart**:
given a restricted `CommFormalGroupLaw K g` induced by `μ_poly : S →ₐ[K] B₁` over a `[CharZero K]`
field `K`, there exists `ε > 0` such that over EVERY complete ultrametric Banach `K`-algebra `B`,
the polydisc `D(B, ε) := {t : Fin g → B // ∀ j, ‖t j‖ ≤ ε}` carries:
- the local chart parameterization `chartPt : D(B, ε) → (S →ₐ[K] B)`,
- mutually inverse analytic bijections `logChart, expChart : D(B, ε) → D(B, ε)`,
- intertwining algebraic multiplication `(eval_{x,y}.comp μ_poly)` with addition `+` on `D(B, ε)`. -/
theorem exists_analytic_groupChart_log_exp
    {K S : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K]
    [CommRing S] [Algebra K S] {g m : ℕ} (C : StandardSmoothChart K S g m)
    (e : S →ₐ[K] K) {r₁ : ℝ} (hr₁ : 0 < r₁) [Fact (0 < r₁)]
    (μ_poly : S →ₐ[K] IsRestricted.subring (R := K) (fun _ : Fin (g + g) ↦ r₁))
    (F : CommFormalGroupLaw K g)
    (hF_eq : ∀ i : Fin g, F.toFun i = formalGroupSeriesOfMul C e μ_poly i)
    (hF_res : ∀ i : Fin g, IsRestricted (fun _ ↦ r₁) (F.toFun i))
    (h_cc_z : ∀ k : Fin m, constantCoeff ((μ_poly (C.evalHom (.X (.inr k))) :
      MvPowerSeries (Fin (g + g)) K)) = e (C.evalHom (.X (.inr k)))) :
    ∃ (ε : ℝ) (_hε : 0 < ε) (_hε_r₁ : ε ≤ r₁),
      ∀ {B : Type*} [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B]
        [CompleteSpace B] [NormedAlgebra K B],
        let D := {t : Fin g → B // ∀ j, ‖t j‖ ≤ ε}
        ∃ (chartPt : D → (S →ₐ[K] B)) (logChart expChart : D → D)
          (algMulPt : D → D → (S →ₐ[K] B)) (groupAdd : D → D → D),
          (∀ t : D, ∀ j : Fin g,
            chartPt t (C.evalHom (.X (.inl j))) = algebraMap K B (e (C.evalHom (.X (.inl j)))) + t.1 j) ∧
          (∀ x y : D, ∀ j : Fin g,
            algMulPt x y (C.evalHom (.X (.inl j))) =
              algebraMap K B (e (C.evalHom (.X (.inl j)))) + (groupAdd x y).1 j) ∧
          (∀ x y : D, algMulPt x y = chartPt (groupAdd x y)) ∧
          Function.Bijective logChart ∧ Function.Bijective expChart ∧
          (∀ t : D, logChart (expChart t) = t) ∧ (∀ t : D, expChart (logChart t) = t) ∧
          (∀ x y : D, (logChart (groupAdd x y)).1 = (logChart x).1 + (logChart y).1) ∧
          (∀ x y : D, algMulPt (expChart x) (expChart y) =
            chartPt (expChart ⟨x.1 + y.1, fun i ↦
              (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (x.2 i) (y.2 i))⟩)) := by
  obtain ⟨r₀, δ_rad, hr₀, hδ_rad, Z, -, hParam⟩ := exists_polydisc_param C e
  obtain ⟨ε₀, hε₀, hlog, hexp, hFε, hLogExp⟩ :=
    F.exists_isRestricted_formalLog_and_formalExp ⟨r₁, hr₁, hF_res⟩
  have hε₀_fact : Fact (0 < ε₀) := ⟨hε₀⟩
  obtain ⟨hlog_norm, hexp_norm, hF_norm, hMain⟩ := hLogExp
  let Mz : ℝ := ∑ k : Fin m, ‖μ_poly (C.evalHom (.X (.inr k))) -
    algebraMap K _ (e (C.evalHom (.X (.inr k))))‖
  have hMz_nn : 0 ≤ Mz := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let r₂ : ℝ := min r₁ (r₁ * (δ_rad / 2) / (Mz + 1))
  have hr₂ : 0 < r₂ := by positivity
  have hr₂_le : r₂ ≤ r₁ := min_le_left _ _
  let ε : ℝ := min ε₀ (min r₀ r₂)
  have hε : 0 < ε := by positivity
  have hε_ε₀ : ε ≤ ε₀ := min_le_left _ _
  have hε_r₀ : ε ≤ r₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hε_r₂ : ε ≤ r₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hε_r₁ : ε ≤ r₁ := hε_r₂.trans hr₂_le
  have hε_fact : Fact (0 < ε) := ⟨hε⟩
  have hlog_ε : ∀ i, ‖(⟨F.formalLog i, isRestricted_of_le hε.le hε_ε₀ (hlog i)⟩ :
      IsRestricted.subring (R := K) (fun _ : Fin g ↦ ε))‖ ≤ ε := fun i ↦ by
    have h1 := norm_rescaled_le_of_constantCoeff_zero hε_ε₀ ⟨F.formalLog i, hlog i⟩ (F.formalLog_constantCoeff i)
    exact h1.trans (calc (ε / ε₀) * ‖(⟨F.formalLog i, hlog i⟩ : IsRestricted.subring (R := K) (fun _ : Fin g ↦ ε₀))‖
      _ ≤ (ε / ε₀) * ε₀ := mul_le_mul_of_nonneg_left (hlog_norm i) (by positivity)
      _ = ε := div_mul_cancel₀ _ hε₀.ne')
  have hexp_ε : ∀ i, ‖(⟨F.formalExp i, isRestricted_of_le hε.le hε_ε₀ (hexp i)⟩ :
      IsRestricted.subring (R := K) (fun _ : Fin g ↦ ε))‖ ≤ ε := fun i ↦ by
    have h1 := norm_rescaled_le_of_constantCoeff_zero hε_ε₀ ⟨F.formalExp i, hexp i⟩ (F.formalExp_constantCoeff i)
    exact h1.trans (calc (ε / ε₀) * ‖(⟨F.formalExp i, hexp i⟩ : IsRestricted.subring (R := K) (fun _ : Fin g ↦ ε₀))‖
      _ ≤ (ε / ε₀) * ε₀ := mul_le_mul_of_nonneg_left (hexp_norm i) (by positivity)
      _ = ε := div_mul_cancel₀ _ hε₀.ne')
  have hF_ε : ∀ i, ‖(⟨F.toFun i, isRestricted_of_le hε.le hε_ε₀ (hFε i)⟩ :
      IsRestricted.subring (R := K) (fun _ : Fin g ⊕ Fin g ↦ ε))‖ ≤ ε := fun i ↦ by
    have h1 := norm_rescaled_le_of_constantCoeff_zero hε_ε₀ ⟨F.toFun i, hFε i⟩ (F.constantCoeff_toFun i)
    exact h1.trans (calc (ε / ε₀) * ‖(⟨F.toFun i, hFε i⟩ : IsRestricted.subring (R := K) (fun _ : Fin g ⊕ Fin g ↦ ε₀))‖
      _ ≤ (ε / ε₀) * ε₀ := mul_le_mul_of_nonneg_left (hF_norm i) (by positivity)
      _ = ε := div_mul_cancel₀ _ hε₀.ne')
  refine ⟨ε, hε, hε_r₁, ?_⟩
  intro B _ _ _ _ _
  let φ := algebraMap K B
  have hφ : ∀ r, ‖φ r‖ ≤ ‖r‖ := fun r ↦ (norm_algebraMap_isom (K := K) (B := B) r).le
  let D := {t : Fin g → B // ∀ j, ‖t j‖ ≤ ε}
  let D₀ := {t : Fin g → B // ∀ j, ‖t j‖ ≤ ε₀}
  let incl : D → D₀ := fun t ↦ ⟨t.1, fun j ↦ (t.2 j).trans hε_ε₀⟩
  let chartPt : D → (S →ₐ[K] B) := fun t ↦
    (hParam t.1 (fun j ↦ (t.2 j).trans hε_r₀)).choose
  have hchartPt : ∀ t : D,
      (∀ j : Fin g, chartPt t (C.evalHom (.X (.inl j))) = φ (e (C.evalHom (.X (.inl j)))) + t.1 j) ∧
      (∀ k : Fin m, ‖chartPt t (C.evalHom (.X (.inr k))) - φ (e (C.evalHom (.X (.inr k))))‖ ≤ δ_rad) ∧
      (∀ φ' : S →ₐ[K] B,
        (∀ j : Fin g, φ' (C.evalHom (.X (.inl j))) = φ (e (C.evalHom (.X (.inl j)))) + t.1 j) →
        (∀ k : Fin m, ‖φ' (C.evalHom (.X (.inr k))) - φ (e (C.evalHom (.X (.inr k))))‖ ≤ δ_rad) →
        φ' = chartPt t) := fun t ↦ by
    have hs := (hParam t.1 (fun j ↦ (t.2 j).trans hε_r₀)).choose_spec
    exact ⟨hs.1, hs.2.2.1, hs.2.2.2⟩
  obtain ⟨-, -, hLE, hEL, hLogAdd, hExpAdd⟩ := hMain (A := B)
  let logChart : D → D := fun t ↦
    ⟨fun i ↦ restrictedEval₂ φ t.1 hφ t.2 ⟨F.formalLog i, isRestricted_of_le hε.le hε_ε₀ (hlog i)⟩,
      fun i ↦ (norm_restrictedEval₂_le φ t.1 hφ t.2 _).trans (hlog_ε i)⟩
  let expChart : D → D := fun t ↦
    ⟨fun i ↦ restrictedEval₂ φ t.1 hφ t.2 ⟨F.formalExp i, isRestricted_of_le hε.le hε_ε₀ (hexp i)⟩,
      fun i ↦ (norm_restrictedEval₂_le φ t.1 hφ t.2 _).trans (hexp_ε i)⟩
  let groupAdd : D → D → D := fun x y ↦
    ⟨fun i ↦ restrictedEval₂ φ (fun k ↦ Sum.elim x.1 y.1 (finSumFinEquiv.symm k)) hφ
        (fun k ↦ by rcases finSumFinEquiv.symm k with r | r <;> simp [x.2, y.2])
        (IsRestricted.renameAlgEquiv finSumFinEquiv (fun _ ↦ ε)
          ⟨F.toFun i, isRestricted_of_le hε.le hε_ε₀ (hFε i)⟩),
      fun i ↦ (norm_restrictedEval₂_le _ _ _ _ _).trans
        ((IsRestricted.norm_renameAlgEquiv finSumFinEquiv (fun _ ↦ ε) _).trans_le (hF_ε i))⟩
  let pairArg : D → D → Fin (g + g) → B := fun x y k ↦ Sum.elim x.1 y.1 (finSumFinEquiv.symm k)
  have hpair_r₁ (x y : D) (k : Fin (g + g)) : ‖pairArg x y k‖ ≤ r₁ := by
    rcases h : finSumFinEquiv.symm k with j | j
    · dsimp only [pairArg]; rw [h, Sum.elim_inl]; exact (x.2 j).trans hε_r₁
    · dsimp only [pairArg]; rw [h, Sum.elim_inr]; exact (y.2 j).trans hε_r₁
  let algMulPt : D → D → (S →ₐ[K] B) := fun x y ↦
    let ev := restrictedEval₂ φ (pairArg x y) hφ (hpair_r₁ x y)
    { ev.comp μ_poly.toRingHom with
      commutes' := fun a ↦ by
        change ev (μ_poly (algebraMap K S a)) = φ a
        rw [μ_poly.commutes]; simp [ev] }
  have hlog_eq (t : D) : (logChart t).1 = (fun i ↦ restrictedEval₂ φ (incl t).1 hφ (incl t).2 ⟨F.formalLog i, hlog i⟩) := by
    ext i; simp only [logChart, restrictedEval₂_apply, TauCeti.Huber.weightedEval_def]; rfl
  have hexp_eq (t : D) : (expChart t).1 = (fun i ↦ restrictedEval₂ φ (incl t).1 hφ (incl t).2 ⟨F.formalExp i, hexp i⟩) := by
    ext i; simp only [expChart, restrictedEval₂_apply, TauCeti.Huber.weightedEval_def]; rfl
  have hadd_eq (x y : D) : (groupAdd x y).1 = (fun i ↦ restrictedEval₂ φ
      (fun k ↦ Sum.elim (incl x).1 (incl y).1 (finSumFinEquiv.symm k)) hφ
      (fun k ↦ by rcases finSumFinEquiv.symm k with r | r <;> simp [(incl x).2, (incl y).2])
      (IsRestricted.renameAlgEquiv finSumFinEquiv (fun _ ↦ ε₀) ⟨F.toFun i, hFε i⟩)) := by
    ext i; simp only [groupAdd, restrictedEval₂_apply, TauCeti.Huber.weightedEval_def]
    rw [IsRestricted.coe_renameAlgEquiv, IsRestricted.coe_renameAlgEquiv]
  have hcongr : ∀ {k : ℕ} {c : Fin k → ℝ} {a b : Fin k → B} (_ : a = b)
      (ha : ∀ i, ‖a i‖ ≤ c i) (hb : ∀ i, ‖b i‖ ≤ c i) (f : IsRestricted.subring (R := K) c),
      restrictedEval₂ φ a hφ ha f = restrictedEval₂ φ b hφ hb f := fun hab ha hb f ↦ by subst hab; rfl
  have hLE_D (t : D) : logChart (expChart t) = t := Subtype.ext <| by
    rw [hlog_eq (expChart t)]
    refine Eq.trans ?_ (congrArg (Subtype.val : D₀ → Fin g → B) (hLE (incl t)))
    ext i; exact hcongr (hexp_eq t) _ _ _
  have hEL_D (t : D) : expChart (logChart t) = t := Subtype.ext <| by
    rw [hexp_eq (logChart t)]
    refine Eq.trans ?_ (congrArg (Subtype.val : D₀ → Fin g → B) (hEL (incl t)))
    ext i; exact hcongr (hlog_eq t) _ _ _
  have halg_x (x y : D) (j : Fin g) :
      algMulPt x y (C.evalHom (.X (.inl j))) = φ (e (C.evalHom (.X (.inl j)))) + (groupAdd x y).1 j := by
    have hF_j : (IsRestricted.renameAlgEquiv finSumFinEquiv (fun _ ↦ ε)
        ⟨F.toFun j, isRestricted_of_le hε.le hε_ε₀ (hFε j)⟩ : MvPowerSeries (Fin (g + g)) K) =
        (μ_poly (C.evalHom (.X (.inl j))) : MvPowerSeries (Fin (g + g)) K) -
          MvPowerSeries.C (e (C.evalHom (.X (.inl j)))) := by
      rw [IsRestricted.coe_renameAlgEquiv]; dsimp only
      rw [hF_eq j]; dsimp only [formalGroupSeriesOfMul]
      exact (renameEquiv K finSumFinEquiv).apply_symm_apply _
    have hdiff : ((μ_poly (C.evalHom (.X (.inl j))) - algebraMap K _ (e (C.evalHom (.X (.inl j)))) :
        IsRestricted.subring (R := K) (fun _ : Fin (g + g) ↦ r₁)) : MvPowerSeries (Fin (g + g)) K) =
        (IsRestricted.renameAlgEquiv finSumFinEquiv (fun _ ↦ ε)
          ⟨F.toFun j, isRestricted_of_le hε.le hε_ε₀ (hFε j)⟩ : MvPowerSeries (Fin (g + g)) K) := by
      rw [AddSubgroupClass.coe_sub, coe_algebraMap_isRestrictedSubring, hF_j]
    have heval : algMulPt x y (C.evalHom (.X (.inl j))) - φ (e (C.evalHom (.X (.inl j)))) = (groupAdd x y).1 j := by
      have h1 : algMulPt x y (C.evalHom (.X (.inl j))) - φ (e (C.evalHom (.X (.inl j)))) =
          restrictedEval₂ φ (pairArg x y) hφ (hpair_r₁ x y)
            (μ_poly (C.evalHom (.X (.inl j))) - algebraMap K _ (e (C.evalHom (.X (.inl j))))) := by
        change restrictedEval₂ φ (pairArg x y) hφ (hpair_r₁ x y) (μ_poly _) - φ _ = _
        rw [map_sub]; simp
      rw [h1]; simp only [groupAdd, restrictedEval₂_apply, TauCeti.Huber.weightedEval_def, hdiff]; rfl
    exact (sub_eq_iff_eq_add.mp heval).trans (add_comm _ _)
  have halg_z (x y : D) (k : Fin m) :
      ‖algMulPt x y (C.evalHom (.X (.inr k))) - φ (e (C.evalHom (.X (.inr k))))‖ ≤ δ_rad := by
    let df := μ_poly (C.evalHom (.X (.inr k))) - algebraMap K _ (e (C.evalHom (.X (.inr k))))
    have hcc0 : constantCoeff (df : MvPowerSeries (Fin (g + g)) K) = 0 := by
      dsimp only [df]; rw [AddSubgroupClass.coe_sub, coe_algebraMap_isRestrictedSubring, map_sub, h_cc_z k, constantCoeff_C, sub_self]
    let df_ε : IsRestricted.subring (R := K) (fun _ : Fin (g + g) ↦ ε) :=
      ⟨df, isRestricted_of_le hε.le hε_r₁ df.property⟩
    have heq_ε : algMulPt x y (C.evalHom (.X (.inr k))) - φ (e (C.evalHom (.X (.inr k)))) =
        restrictedEval₂ φ (pairArg x y) hφ
          (fun l ↦ by
            rcases h : finSumFinEquiv.symm l with j | j
            · dsimp only [pairArg]; rw [h, Sum.elim_inl]; exact x.2 j
            · dsimp only [pairArg]; rw [h, Sum.elim_inr]; exact y.2 j) df_ε := by
      have h1 : algMulPt x y (C.evalHom (.X (.inr k))) - φ (e (C.evalHom (.X (.inr k)))) =
          restrictedEval₂ φ (pairArg x y) hφ (hpair_r₁ x y) df := by
        change restrictedEval₂ φ (pairArg x y) hφ (hpair_r₁ x y) (μ_poly _) - φ _ = _
        dsimp only [df]; rw [map_sub]; simp
      rw [h1]; simp only [restrictedEval₂_apply, TauCeti.Huber.weightedEval_def]; rfl
    rw [heq_ε]
    refine (norm_restrictedEval₂_le _ _ _ _ _).trans ((norm_rescaled_le_of_constantCoeff_zero hε_r₁ df hcc0).trans ?_)
    have hdf_le : ‖df‖ ≤ Mz := Finset.single_le_sum (f := fun l ↦ ‖μ_poly (C.evalHom (.X (.inr l))) -
      algebraMap K _ (e (C.evalHom (.X (.inr l))))‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ k)
    have hε_bd : ε ≤ r₁ * (δ_rad / 2) / (Mz + 1) := hε_r₂.trans (min_le_right _ _)
    have h2 : Mz / (Mz + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    calc (ε / r₁) * ‖df‖ ≤ ((r₁ * (δ_rad / 2) / (Mz + 1)) / r₁) * Mz := by gcongr
      _ = (δ_rad / 2) * (Mz / (Mz + 1)) := by field_simp [hr₁.ne']
      _ ≤ (δ_rad / 2) * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ δ_rad := by linarith
  have halg_eq (x y : D) : algMulPt x y = chartPt (groupAdd x y) :=
    (hchartPt (groupAdd x y)).2.2 (algMulPt x y) (halg_x x y) (halg_z x y)
  refine ⟨chartPt, logChart, expChart, algMulPt, groupAdd, fun t ↦ (hchartPt t).1, halg_x, halg_eq,
    ⟨fun a b h ↦ by simpa [hEL_D] using congrArg expChart h, fun y ↦ ⟨expChart y, hLE_D y⟩⟩,
    ⟨fun a b h ↦ by simpa [hLE_D] using congrArg logChart h, fun y ↦ ⟨logChart y, hEL_D y⟩⟩,
    hLE_D, hEL_D, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · rw [hlog_eq (groupAdd x y), hlog_eq x, hlog_eq y]
    refine Eq.trans ?_ (hLogAdd (incl x) (incl y))
    ext i; exact hcongr (hadd_eq x y) _ _ _
  · have hsum_arg : (fun k ↦ Sum.elim (incl (expChart x)).1 (incl (expChart y)).1 (finSumFinEquiv.symm k)) =
        (fun k ↦ Sum.elim (fun i ↦ restrictedEval₂ φ (incl x).1 hφ (incl x).2 ⟨F.formalExp i, hexp i⟩)
          (fun i ↦ restrictedEval₂ φ (incl y).1 hφ (incl y).2 ⟨F.formalExp i, hexp i⟩) (finSumFinEquiv.symm k)) := by
      ext k; rcases h : finSumFinEquiv.symm k with r | r <;> simp [incl, ← hexp_eq]
    have h2 : groupAdd (expChart x) (expChart y) = expChart ⟨x.1 + y.1, fun i ↦
        (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (x.2 i) (y.2 i))⟩ := Subtype.ext <| by
      rw [hadd_eq, hexp_eq ⟨x.1 + y.1, _⟩]
      refine Eq.trans ?_ (hExpAdd (incl x) (incl y))
      ext i; exact hcongr hsum_arg _ _ _
    rw [halg_eq, h2]

end GroupChart

end Lib.AlgebraicGeometry.Degeneration
