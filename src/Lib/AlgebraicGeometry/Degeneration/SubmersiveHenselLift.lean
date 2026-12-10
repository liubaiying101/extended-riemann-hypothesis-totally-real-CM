module

public import Lib.AlgebraicGeometry.Degeneration.SubmersiveHenselBase
public import Mathlib.RingTheory.Smooth.StandardSmooth
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Standard-Smooth Charts and Ultrametric Hensel Lifting

* `StandardSmoothChart`: explicit standard-smooth presentation `K[x, z] / (P) ≃ S`.
* `exists_standardSmoothChart_of_submersivePresentation`: extraction from `SubmersivePresentation`.
* `exists_standardSmoothChart_of_isStandardSmoothOfRelativeDimension`: extraction from standard-smoothness.
* `existsUnique_algHom_of_approx`: ultrametric Hensel lifting with constants independent of `B`.
-/

@[expose] public section
noncomputable section

namespace Lib.AlgebraicGeometry.Degeneration

open MvPolynomial

section Chart

/-- An explicit standard-smooth presentation of a `K`-algebra `S` of relative dimension `g`:
`S ≃ₐ[K] MvPolynomial (Fin g ⊕ Fin m) K ⧸ Ideal.span (Set.range P)` where `det (∂P_i / ∂z_j)`
maps to a unit in `S`. -/
structure StandardSmoothChart (K : Type*) [CommRing K] (S : Type*) [CommRing S] [Algebra K S]
    (g m : ℕ) where
  P : Fin m → MvPolynomial (Fin g ⊕ Fin m) K
  evalHom : MvPolynomial (Fin g ⊕ Fin m) K →ₐ[K] S
  surj : Function.Surjective evalHom
  ker_eq : RingHom.ker evalHom.toRingHom = Ideal.span (Set.range P)
  jacDet_isUnit : IsUnit (evalHom (Matrix.of fun i j : Fin m ↦ MvPolynomial.pderiv (Sum.inr j) (P i)).det)

/-- Any finite `Algebra.SubmersivePresentation` of relative dimension `g` yields a
`StandardSmoothChart`. -/
theorem exists_standardSmoothChart_of_submersivePresentation
    {K S ι σ : Type*} [CommRing K] [CommRing S] [Algebra K S] [Finite ι] [Finite σ]
    (P : Algebra.SubmersivePresentation K S ι σ) {g : ℕ} (hg : Nat.card ι - Nat.card σ = g) :
    ∃ m : ℕ, Nonempty (StandardSmoothChart K S g m) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have : Fintype σ := Fintype.ofFinite σ
  let m : ℕ := Fintype.card σ
  let f : Fin m ≃ σ := (Fintype.equivFin σ).symm
  let eσ : Set.range P.map ≃ Fin m := (Equiv.ofInjective P.map P.map_inj).symm.trans f.symm
  have hcard_compl : Fintype.card ↑(Set.range P.map)ᶜ = g := by
    have h1 := Fintype.card_subtype_compl (· ∈ Set.range P.map)
    have h2 : Fintype.card (Set.range P.map) = Fintype.card σ :=
      Fintype.card_congr (Equiv.ofInjective P.map P.map_inj).symm
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hg
    change Fintype.card { x // x ∉ Set.range P.map } = g
    rw [h1, h2, hg]
  let eι : Fin g ⊕ Fin m ≃ ι :=
    ((Fintype.equivFinOfCardEq hcard_compl).symm.sumCongr eσ.symm).trans
      ((Equiv.sumComm _ _).trans (Equiv.Set.sumCompl (Set.range P.map)))
  let Q := P.reindex eι f
  have hQmap : Q.map = Sum.inr := by
    ext j; apply eι.injective
    have hs : (Equiv.Set.sumCompl (Set.range P.map)).symm (P.map (f j)) =
        Sum.inl ⟨P.map (f j), f j, rfl⟩ := by simp [Equiv.symm_apply_eq]
    simp [Q, Algebra.PreSubmersivePresentation.reindex_map, eι, eσ, hs]
  refine ⟨m, ⟨{
    P := Q.relation
    evalHom := aeval Q.val
    surj := Q.aeval_val_surjective
    ker_eq := by
      change RingHom.ker ↑(aeval Q.val : MvPolynomial (Fin g ⊕ Fin m) K →ₐ[K] S) = _
      rw [← Q.ker_eq_ker_aeval_val, Q.span_range_relation_eq_ker]
    jacDet_isUnit := by
      have hdet : (Matrix.of fun i j : Fin m ↦ pderiv (Sum.inr j) (Q.relation i)).det =
          Q.jacobiMatrix.det := by
        rw [← Matrix.det_transpose]; congr 1; ext i j
        simp [Algebra.PreSubmersivePresentation.jacobiMatrix_apply, hQmap]
      rw [hdet, ← Q.algebraMap_apply, ← Q.jacobian_eq_jacobiMatrix_det]
      exact Q.jacobian_isUnit
  }⟩⟩

/-- Any `Algebra.IsStandardSmoothOfRelativeDimension g K S` algebra admits a `StandardSmoothChart`. -/
theorem exists_standardSmoothChart_of_isStandardSmoothOfRelativeDimension
    {K S : Type*} [CommRing K] [CommRing S] [Algebra K S] {g : ℕ}
    [H : Algebra.IsStandardSmoothOfRelativeDimension g K S] :
    ∃ m : ℕ, Nonempty (StandardSmoothChart K S g m) := by
  obtain ⟨ι, σ, _, _, P, hP⟩ := H.out
  exact exists_standardSmoothChart_of_submersivePresentation P hP

end Chart

section HenselLift

private lemma factor_algHom_chart {K S B : Type*} [CommRing K] [CommRing S] [Algebra K S]
    [CommRing B] [Algebra K B] {g m : ℕ} (C : StandardSmoothChart K S g m)
    (x : Fin g → B) (z : Fin m → B) (hz : ∀ i : Fin m, aeval (Sum.elim x z) (C.P i) = 0) :
    ∃ φ : S →ₐ[K] B, ∀ p : MvPolynomial (Fin g ⊕ Fin m) K, φ (C.evalHom p) = aeval (Sum.elim x z) p := by
  let ψ : MvPolynomial (Fin g ⊕ Fin m) K →ₐ[K] B := aeval (Sum.elim x z)
  have hker : RingHom.ker ↑C.evalHom ≤ RingHom.ker ↑ψ := by
    change RingHom.ker C.evalHom.toRingHom ≤ _; rw [C.ker_eq, Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact hz i
  let e := Ideal.quotientKerAlgEquivOfSurjective C.surj
  refine ⟨(Ideal.Quotient.liftₐ _ ψ hker).comp e.symm.toAlgHom, fun p ↦ ?_⟩
  have he : e.symm (C.evalHom p) = Ideal.Quotient.mk _ p :=
    e.injective (by simp [e])
  change (Ideal.Quotient.liftₐ _ ψ hker) (e.symm (C.evalHom p)) = ψ p
  rw [he]; rfl

theorem pi_norm_add_le_max {ι B : Type*} [Fintype ι] [SeminormedAddCommGroup B] [IsUltrametricDist B]
    (u v : ι → B) : ‖u + v‖ ≤ max ‖u‖ ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (le_max_iff.mpr (Or.inl (norm_nonneg u)))).2 fun i ↦
    (IsUltrametricDist.norm_add_le_max (u i) (v i)).trans
      (max_le ((norm_le_pi_norm u i).trans (le_max_left _ _)) ((norm_le_pi_norm v i).trans (le_max_right _ _)))

def chartDeltaRad {g m : ℕ} {K : Type*} [NontriviallyNormedField K]
    (P : Fin m → MvPolynomial (Fin g ⊕ Fin m) K) (R M_J : ℝ) : ℝ :=
  (2 * max 1 (sysTaylorConst P (R + 1) * max 1 M_J))⁻¹

def chartDeltaRes {g m : ℕ} {K : Type*} [NontriviallyNormedField K]
    (P : Fin m → MvPolynomial (Fin g ⊕ Fin m) K) (R M_J : ℝ) : ℝ :=
  (2 * max 1 M_J * max 1 (sysTaylorConst P (R + 1) * max 1 M_J))⁻¹

theorem chartDeltaRad_pos {g m : ℕ} {K : Type*} [NontriviallyNormedField K]
    (P : Fin m → MvPolynomial (Fin g ⊕ Fin m) K) (R M_J : ℝ) : 0 < chartDeltaRad P R M_J := by
  have h1 : 0 < max 1 (sysTaylorConst P (R + 1) * max 1 M_J) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  dsimp [chartDeltaRad]; positivity

theorem chartDeltaRes_pos {g m : ℕ} {K : Type*} [NontriviallyNormedField K]
    (P : Fin m → MvPolynomial (Fin g ⊕ Fin m) K) (R M_J : ℝ) : 0 < chartDeltaRes P R M_J := by
  have h1 : 0 < max 1 M_J := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h2 : 0 < max 1 (sysTaylorConst P (R + 1) * max 1 M_J) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  dsimp [chartDeltaRes]; positivity

/-- Explicit-constant form of `existsUnique_algHom_of_approx` using `chartDeltaRes` and `chartDeltaRad`,
completely independent of the target algebra `B` and its universe. -/
theorem existsUnique_algHom_of_approx_at
    {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {S : Type*} [CommRing S] [Algebra K S] {g m : ℕ} (C : StandardSmoothChart K S g m)
    (R M_J : ℝ) (hR : 1 ≤ R)
    {B : Type*} [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B]
    [CompleteSpace B] [NormedAlgebra K B]
    (x₀ : Fin g → B) (z₀ : Fin m → B) (Jinv : Matrix (Fin m) (Fin m) B)
    (hx₀ : ‖x₀‖ ≤ R) (hz₀ : ‖z₀‖ ≤ R) (hJinv : matNorm Jinv ≤ M_J)
    (hJapprox : matNorm (Jinv * (Matrix.of fun i j : Fin m ↦
      aeval (Sum.elim x₀ z₀) (pderiv (Sum.inr j) (C.P i))) - 1) < 1)
    (hres : ∀ i : Fin m, ‖aeval (Sum.elim x₀ z₀) (C.P i)‖ ≤ chartDeltaRes C.P R M_J) :
    ∃ φ : S →ₐ[K] B,
      (∀ j : Fin g, φ (C.evalHom (.X (.inl j))) = x₀ j) ∧
      (∀ i : Fin m, ‖φ (C.evalHom (.X (.inr i))) - z₀ i‖ ≤ chartDeltaRad C.P R M_J) ∧
      (∀ i : Fin m, ‖φ (C.evalHom (.X (.inr i))) - z₀ i‖ ≤
        matNorm Jinv * ‖fun k ↦ aeval (Sum.elim x₀ z₀) (C.P k)‖) ∧
      (∀ φ' : S →ₐ[K] B,
        (∀ j : Fin g, φ' (C.evalHom (.X (.inl j))) = x₀ j) →
        (∀ i : Fin m, ‖φ' (C.evalHom (.X (.inr i))) - z₀ i‖ ≤ chartDeltaRad C.P R M_J) → φ' = φ) := by
  let L : ℝ := sysTaylorConst C.P (R + 1)
  have hL_nn : 0 ≤ L := sysTaylorConst_nonneg C.P (by linarith)
  let M : ℝ := max 1 M_J
  have hM₁ : 1 ≤ M := le_max_left _ _
  let δ_rad : ℝ := chartDeltaRad C.P R M_J
  let δ_res : ℝ := chartDeltaRes C.P R M_J
  have hδ_rad_def : δ_rad = (2 * max 1 (L * M))⁻¹ := rfl
  have hδ_res_def : δ_res = (2 * M * max 1 (L * M))⁻¹ := rfl
  have hδ_res_pos : 0 < δ_res := chartDeltaRes_pos C.P R M_J
  have hδ_rad_pos : 0 < δ_rad := chartDeltaRad_pos C.P R M_J
  have hLM_pos : 0 < max 1 (L * M) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  change ∀ i : Fin m, ‖aeval (Sum.elim x₀ z₀) (C.P i)‖ ≤ δ_res at hres
  change ∃ φ : S →ₐ[K] B, (∀ j, _) ∧ (∀ i, _ ≤ δ_rad) ∧ (∀ i, _) ∧ (∀ φ', _ → (∀ i, _ ≤ δ_rad) → _)
  let J₀ : Matrix (Fin m) (Fin m) B := Matrix.of fun i j ↦ aeval (Sum.elim x₀ z₀) (pderiv (.inr j) (C.P i))
  obtain ⟨Jinv', hJ', hJ'_norm⟩ := exists_matrix_left_inv_of_matNorm_sub_one_lt_one Jinv J₀ hJapprox
  let Q : Fin m → MvPolynomial (Fin m) B := fun i ↦
    eval₂ (MvPolynomial.C.comp (algebraMap K B)) (Sum.elim (fun j ↦ MvPolynomial.C (x₀ j)) MvPolynomial.X) (C.P i)
  have hQ_eval (i : Fin m) (y : Fin m → B) : eval y (Q i) = aeval (Sum.elim x₀ y) (C.P i) :=
    (eval_sub_pderiv_eq x₀ (C.P i)).1 y
  have hQ_jac : jacSys Q z₀ = J₀ := by ext i j; exact (eval_sub_pderiv_eq x₀ (C.P i)).2 j z₀
  have hR1 : 1 ≤ R + 1 := by linarith
  have hTaylor : ∀ z h : Fin m → B, ‖z‖ ≤ max 1 (‖z₀‖ + 1) → ‖h‖ ≤ max 1 (‖z₀‖ + 1) →
      ‖evalSys Q (z + h) - evalSys Q z - (jacSys Q z).mulVec h‖ ≤ L * ‖h‖ ^ 2 ∧
        matNorm (jacSys Q (z + h) - jacSys Q z) ≤ L * ‖h‖ := fun z h hz hh ↦
    sys_taylor_bound C.P hR1 x₀ (hx₀.trans (le_add_of_nonneg_right zero_le_one)) z h
      (hz.trans (max_le hR1 (by linarith))) (hh.trans (max_le hR1 (by linarith)))
  let M' : ℝ := max 1 (matNorm Jinv')
  have hM'_le : M' ≤ M := max_le hM₁ (hJ'_norm.trans (hJinv.trans (le_max_right _ _)))
  have hres_norm : ‖evalSys Q z₀‖ ≤ δ_res := (pi_norm_le_iff_of_nonneg hδ_res_pos.le).2 fun i ↦ by
    simpa [evalSys, hQ_eval] using hres i
  have hball : ‖evalSys Q z₀‖ * M' ≤ 1 := by
    calc ‖evalSys Q z₀‖ * M' ≤ δ_res * M := mul_le_mul hres_norm hM'_le (by positivity) hδ_res_pos.le
      _ = (2 * max 1 (L * M))⁻¹ := by rw [hδ_res_def]; field_simp
      _ ≤ 1 := by rw [inv_le_one₀ (by positivity)]; linarith [le_max_left 1 (L * M)]
  have hconv : L * M' ^ 2 * ‖evalSys Q z₀‖ < 1 := by
    calc L * M' ^ 2 * ‖evalSys Q z₀‖ ≤ L * M ^ 2 * δ_res := by gcongr
      _ = (L * M) / (2 * max 1 (L * M)) := by rw [hδ_res_def]; field_simp
      _ ≤ (max 1 (L * M)) / (2 * max 1 (L * M)) := by gcongr; exact le_max_right _ _
      _ = 1 / 2 := by field_simp
      _ < 1 := by norm_num
  obtain ⟨z, ⟨hz_eq, hz_rad⟩, -⟩ := existsUnique_mvNewton_root Q z₀ Jinv'
    (hQ_jac ▸ mul_eq_one_comm.mp hJ') hL_nn hTaylor hball hconv
  have hz_sol : ∀ i : Fin m, aeval (Sum.elim x₀ z) (C.P i) = 0 := fun i ↦ by
    rw [← hQ_eval]; exact congrFun hz_eq i
  have hM_rad : M * δ_res = δ_rad := by rw [hδ_res_def, hδ_rad_def]; field_simp
  have hz_δrad : ‖z - z₀‖ ≤ δ_rad :=
    hz_rad.trans ((mul_le_mul hM'_le hres_norm (norm_nonneg _) (by positivity)).trans hM_rad.le)
  have hδ_le_one : δ_rad ≤ 1 := by rw [hδ_rad_def, inv_le_one₀ (by positivity)]; linarith [le_max_left 1 (L * M)]
  have hMLδ : M * L * δ_rad ≤ 1 / 2 := by
    calc M * L * δ_rad = (L * M) / (2 * max 1 (L * M)) := by rw [hδ_rad_def]; field_simp
      _ ≤ (max 1 (L * M)) / (2 * max 1 (L * M)) := by gcongr; exact le_max_right _ _
      _ = 1 / 2 := by field_simp
  have hM' : matNorm Jinv' ≤ M := hJ'_norm.trans (hJinv.trans (le_max_right _ _))
  have hz_sharp : ‖z - z₀‖ ≤ matNorm Jinv * ‖evalSys Q z₀‖ := by
    have ht := (hTaylor z₀ (z - z₀) ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _))
      ((hz_δrad.trans hδ_le_one).trans (le_max_left _ _))).1
    rw [add_sub_cancel, hz_eq, hQ_jac, zero_sub,
      show -evalSys Q z₀ - J₀.mulVec (z - z₀) = -(evalSys Q z₀ + J₀.mulVec (z - z₀)) by abel,
      norm_neg] at ht
    have hid : z - z₀ = -Jinv'.mulVec (evalSys Q z₀) + Jinv'.mulVec (evalSys Q z₀ + J₀.mulVec (z - z₀)) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hJ', Matrix.one_mulVec]; abel
    have hrem : ‖Jinv'.mulVec (evalSys Q z₀ + J₀.mulVec (z - z₀))‖ ≤ (1 / 2) * ‖z - z₀‖ := by
      refine (norm_mulVec_le Jinv' _).trans ?_
      have h2 : ‖evalSys Q z₀ + J₀.mulVec (z - z₀)‖ ≤ L * (δ_rad * ‖z - z₀‖) :=
        ht.trans (by rw [sq]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hz_δrad (norm_nonneg _)) hL_nn)
      calc matNorm Jinv' * ‖evalSys Q z₀ + J₀.mulVec (z - z₀)‖
          ≤ M * (L * (δ_rad * ‖z - z₀‖)) := mul_le_mul hM' h2 (norm_nonneg _) (by positivity)
        _ = (M * L * δ_rad) * ‖z - z₀‖ := by ring
        _ ≤ (1 / 2) * ‖z - z₀‖ := mul_le_mul_of_nonneg_right hMLδ (norm_nonneg _)
    have hmax : ‖z - z₀‖ ≤ max (matNorm Jinv' * ‖evalSys Q z₀‖) ((1 / 2) * ‖z - z₀‖) := by
      conv_lhs => rw [hid]
      exact (pi_norm_add_le_max _ _).trans (max_le_max (by rw [norm_neg]; exact norm_mulVec_le _ _) hrem)
    have hle1 : ‖z - z₀‖ ≤ matNorm Jinv' * ‖evalSys Q z₀‖ := by
      by_contra hlt; push Not at hlt
      have hpos : 0 < ‖z - z₀‖ := (mul_nonneg (matNorm_nonneg Jinv') (norm_nonneg _)).trans_lt hlt
      rcases le_max_iff.mp hmax with h | h
      · exact (lt_of_le_of_lt h hlt).false
      · linarith
    exact hle1.trans (mul_le_mul_of_nonneg_right hJ'_norm (norm_nonneg _))
  obtain ⟨φ, hφ_eq⟩ := factor_algHom_chart C x₀ z hz_sol
  refine ⟨φ, fun j ↦ by rw [hφ_eq]; simp, fun i ↦ by
    rw [hφ_eq, aeval_X, Sum.elim_inr]; exact (norm_le_pi_norm (z - z₀) i).trans hz_δrad,
    fun i ↦ by
      rw [hφ_eq, aeval_X, Sum.elim_inr]
      refine (norm_le_pi_norm (z - z₀) i).trans (hz_sharp.trans (mul_le_mul_of_nonneg_left ?_ (matNorm_nonneg Jinv)))
      rw [show evalSys Q z₀ = fun k ↦ aeval (Sum.elim x₀ z₀) (C.P k) by ext k; rw [evalSys, hQ_eval]],
    fun φ' hφ'x hφ'z ↦ ?_⟩
  let z' : Fin m → B := fun i ↦ φ' (C.evalHom (.X (.inr i)))
  have hcomp' : φ'.comp C.evalHom = aeval (Sum.elim x₀ z') := by
    apply MvPolynomial.algHom_ext; rintro (j | i) <;> simp [hφ'x, z']
  have hz'_sol : evalSys Q z' = 0 := funext fun i ↦ by
    rw [evalSys, hQ_eval]
    have hker : C.evalHom (C.P i) = 0 := RingHom.mem_ker.mp (C.ker_eq ▸ Ideal.subset_span ⟨i, rfl⟩)
    have hval : φ' (C.evalHom (C.P i)) = 0 := by rw [hker, map_zero]
    rw [← AlgHom.comp_apply, hcomp'] at hval; simpa using hval
  have hz'_rad : ‖z' - z₀‖ ≤ δ_rad := (pi_norm_le_iff_of_nonneg hδ_rad_pos.le).2 hφ'z
  have hz'_eq : z' = z := by
    have hzz' : ‖z' - z‖ ≤ δ_rad := by
      rw [show z' - z = (z' - z₀) - (z - z₀) by abel, sub_eq_add_neg]
      exact (pi_norm_add_le_max _ _).trans (max_le hz'_rad (by rw [norm_neg]; exact hz_δrad))
    have hz_R1 : ‖z‖ ≤ max 1 (‖z₀‖ + 1) := by
      rw [show z = z₀ + (z - z₀) by abel]
      exact (pi_norm_add_le_max _ _).trans (max_le ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _))
        ((hz_δrad.trans hδ_le_one).trans (le_max_left _ _)))
    have ht1 := (hTaylor z (z' - z) hz_R1 ((hzz'.trans hδ_le_one).trans (le_max_left _ _))).1
    rw [add_sub_cancel, hz'_sol, hz_eq, sub_zero, zero_sub, norm_neg] at ht1
    have ht2 := (hTaylor z₀ (z - z₀) ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _))
      ((hz_δrad.trans hδ_le_one).trans (le_max_left _ _))).2
    rw [add_sub_cancel, hQ_jac] at ht2
    have hid : z' - z = Jinv'.mulVec ((jacSys Q z).mulVec (z' - z)) -
        Jinv'.mulVec ((jacSys Q z - J₀).mulVec (z' - z)) := by
      have hdiff : (jacSys Q z).mulVec (z' - z) - (jacSys Q z - J₀).mulVec (z' - z) = J₀.mulVec (z' - z) := by
        rw [Matrix.sub_mulVec]; abel
      rw [← Matrix.mulVec_sub, hdiff, Matrix.mulVec_mulVec, hJ', Matrix.one_mulVec]
    have hhalf : ‖z' - z‖ ≤ (1 / 2) * ‖z' - z‖ := by
      conv_lhs => rw [hid, sub_eq_add_neg]
      refine (pi_norm_add_le_max _ _).trans (max_le ?_ ?_)
      · calc ‖Jinv'.mulVec ((jacSys Q z).mulVec (z' - z))‖
            ≤ matNorm Jinv' * ‖(jacSys Q z).mulVec (z' - z)‖ := norm_mulVec_le _ _
          _ ≤ M * (L * ‖z' - z‖ ^ 2) := mul_le_mul hM' ht1 (norm_nonneg _) (by positivity)
          _ ≤ M * (L * (δ_rad * ‖z' - z‖)) := by gcongr; rw [sq]; exact mul_le_mul_of_nonneg_right hzz' (norm_nonneg _)
          _ = (M * L * δ_rad) * ‖z' - z‖ := by ring
          _ ≤ (1 / 2) * ‖z' - z‖ := mul_le_mul_of_nonneg_right hMLδ (norm_nonneg _)
      · rw [norm_neg]
        calc ‖Jinv'.mulVec ((jacSys Q z - J₀).mulVec (z' - z))‖
            ≤ matNorm Jinv' * ‖(jacSys Q z - J₀).mulVec (z' - z)‖ := norm_mulVec_le _ _
          _ ≤ M * (matNorm (jacSys Q z - J₀) * ‖z' - z‖) := mul_le_mul hM' (norm_mulVec_le _ _) (norm_nonneg _) (by positivity)
          _ ≤ M * ((L * ‖z - z₀‖) * ‖z' - z‖) := by gcongr
          _ ≤ M * ((L * δ_rad) * ‖z' - z‖) := by gcongr
          _ = (M * L * δ_rad) * ‖z' - z‖ := by ring
          _ ≤ (1 / 2) * ‖z' - z‖ := mul_le_mul_of_nonneg_right hMLδ (norm_nonneg _)
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))
  ext s; obtain ⟨p, rfl⟩ := C.surj s; rw [hφ_eq, ← AlgHom.comp_apply, hcomp', hz'_eq]

/-- **Hensel lifting for standard-smooth charts**: given `R ≥ 1` and `M_J ≥ 0`, there exist
explicit `δ_res > 0` and `δ_rad > 0` (independent of `B`) such that any approximate solution
`(x₀, z₀)` in a complete ultrametric Banach `K`-algebra `B` with `‖x₀‖ ≤ R`, `‖z₀‖ ≤ R`,
`matNorm Jinv ≤ M_J`, `matNorm (Jinv * evalJac(x₀, z₀) - 1) < 1`, and residual `≤ δ_res`
lifts uniquely to `φ : S →ₐ[K] B` with `φ(x_j) = x₀ j`, `‖φ(z_i) - z₀ i‖ ≤ δ_rad`,
and `‖φ(z_i) - z₀ i‖ ≤ matNorm Jinv * ‖evalSys(x₀, z₀)‖`. -/
theorem existsUnique_algHom_of_approx
    {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {S : Type*} [CommRing S] [Algebra K S] {g m : ℕ} (C : StandardSmoothChart K S g m)
    (R M_J : ℝ) (hR : 1 ≤ R) (_hMJ : 0 ≤ M_J) :
    ∃ δ_res > 0, ∃ δ_rad > 0,
      ∀ {B : Type*} [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B]
        [CompleteSpace B] [NormedAlgebra K B]
        (x₀ : Fin g → B) (z₀ : Fin m → B) (Jinv : Matrix (Fin m) (Fin m) B),
        ‖x₀‖ ≤ R → ‖z₀‖ ≤ R → matNorm Jinv ≤ M_J →
        matNorm (Jinv * (Matrix.of fun i j : Fin m ↦
          aeval (Sum.elim x₀ z₀) (pderiv (Sum.inr j) (C.P i))) - 1) < 1 →
        (∀ i : Fin m, ‖aeval (Sum.elim x₀ z₀) (C.P i)‖ ≤ δ_res) →
        ∃ φ : S →ₐ[K] B,
          (∀ j : Fin g, φ (C.evalHom (.X (.inl j))) = x₀ j) ∧
          (∀ i : Fin m, ‖φ (C.evalHom (.X (.inr i))) - z₀ i‖ ≤ δ_rad) ∧
          (∀ i : Fin m, ‖φ (C.evalHom (.X (.inr i))) - z₀ i‖ ≤
            matNorm Jinv * ‖fun k ↦ aeval (Sum.elim x₀ z₀) (C.P k)‖) ∧
          (∀ φ' : S →ₐ[K] B,
            (∀ j : Fin g, φ' (C.evalHom (.X (.inl j))) = x₀ j) →
            (∀ i : Fin m, ‖φ' (C.evalHom (.X (.inr i))) - z₀ i‖ ≤ δ_rad) → φ' = φ) :=
  ⟨chartDeltaRes C.P R M_J, chartDeltaRes_pos C.P R M_J, chartDeltaRad C.P R M_J,
    chartDeltaRad_pos C.P R M_J, fun x₀ z₀ Jinv hx₀ hz₀ hJinv hJapprox hres ↦
      existsUnique_algHom_of_approx_at C R M_J hR x₀ z₀ Jinv hx₀ hz₀ hJinv hJapprox hres⟩

end HenselLift

end Lib.AlgebraicGeometry.Degeneration
