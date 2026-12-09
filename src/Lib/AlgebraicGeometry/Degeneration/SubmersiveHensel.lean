module

public import Lib.AlgebraicGeometry.Degeneration.SubmersiveHenselLift
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Eval
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Analytic Polydisc Parameterization of Standard-Smooth Charts

* `exists_polydisc_param`: functorial restricted power series parameterization around a `K`-point,
  re-exporting `SubmersiveHenselLift`.
-/

@[expose] public section
noncomputable section

namespace Lib.AlgebraicGeometry.Degeneration

open MvPolynomial

theorem norm_algebraMap_isom {K B : Type*} [NontriviallyNormedField K] [NormedCommRing B]
    [NormOneClass B] [NormedAlgebra K B] (a : K) : ‖algebraMap K B a‖ = ‖a‖ := by
  rw [Algebra.algebraMap_eq_smul_one, norm_smul, norm_one, mul_one]

private lemma restrictedEval₂_zero {k : ℕ} {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] (r₀ : ℝ) (hr₀ : 0 < r₀)
    (f : MvPowerSeries.IsRestricted.subring (R := K) (fun _ : Fin k ↦ r₀)) :
    MvPowerSeries.restrictedEval₂ (RingHom.id K) (0 : Fin k → K) (fun _ ↦ le_rfl)
      (fun _ ↦ by simpa using hr₀.le) f = MvPowerSeries.constantCoeff (f : MvPowerSeries (Fin k) K) := by
  have hsum := MvPowerSeries.hasSum_restrictedEval₂ (RingHom.id K) (0 : Fin k → K)
    (fun _ ↦ le_rfl) (fun _ ↦ by simpa using hr₀.le) f
  have h0 : ∀ t : Fin k →₀ ℕ, t ≠ 0 → TauCeti.Huber.weightedEvalTerm (RingHom.id K) (0 : Fin k → K) f t = 0 := by
    intro t ht
    obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp ht
    rw [TauCeti.Huber.weightedEvalTerm_def, Finset.prod_eq_zero (Finset.mem_univ j)
      (by simp [zero_pow hj]), mul_zero]
  have heq : TauCeti.Huber.weightedEvalTerm (RingHom.id K) (0 : Fin k → K) f 0 =
      MvPowerSeries.constantCoeff (f : MvPowerSeries (Fin k) K) := by
    rw [TauCeti.Huber.weightedEvalTerm_def]; simp [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact hsum.unique (heq ▸ hasSum_single 0 fun t ht ↦ h0 t ht)

private lemma approx_at_shift {g m : ℕ} {K B : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B] [NormedAlgebra K B]
    (P : Fin m → MvPolynomial (Fin g ⊕ Fin m) K) (px : Fin g → K) (pz : Fin m → K)
    (hp_sol : ∀ i : Fin m, aeval (Sum.elim px pz) (P i) = 0)
    (Jinv : Matrix (Fin m) (Fin m) K)
    (hJinv_mul : Jinv * (Matrix.of fun i j : Fin m ↦ aeval (Sum.elim px pz) (pderiv (.inr j) (P i))) = 1)
    {R r₀ δ_res : ℝ} (hR : 1 ≤ R) (hRpx : ‖px‖ + 1 ≤ R) (hRpz : ‖pz‖ + 1 ≤ R)
    (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1)
    (hr₀_res : (sysTaylorConst P R + ∑ i : Fin m, polyWeightBound (polyShiftDiff (P i)) 1 R) * r₀ ≤ δ_res)
    (hr₀_jac : matNorm Jinv * ((sysTaylorConst P R + ∑ i : Fin m, polyWeightBound (polyShiftDiff (P i)) 1 R) * r₀) < 1)
    (t : Fin g → B) (ht : ∀ j, ‖t j‖ ≤ r₀) :
    let px_B : Fin g → B := fun j ↦ algebraMap K B (px j)
    let pz_B : Fin m → B := fun i ↦ algebraMap K B (pz i)
    let Jinv_B : Matrix (Fin m) (Fin m) B := (algebraMap K B).mapMatrix Jinv
    ‖px_B + t‖ ≤ R ∧ ‖pz_B‖ ≤ R ∧ matNorm Jinv_B ≤ matNorm Jinv ∧
      matNorm (Jinv_B * (Matrix.of fun i j : Fin m ↦
        aeval (Sum.elim (px_B + t) pz_B) (pderiv (Sum.inr j) (P i))) - 1) < 1 ∧
      (∀ i : Fin m, ‖aeval (Sum.elim (px_B + t) pz_B) (P i)‖ ≤ δ_res) := by
  intro px_B pz_B Jinv_B
  let C_err : ℝ := sysTaylorConst P R + ∑ i : Fin m, polyWeightBound (polyShiftDiff (P i)) 1 R
  have hCerr_nn : 0 ≤ C_err := add_nonneg (sysTaylorConst_nonneg P (zero_le_one.trans hR))
    (Finset.sum_nonneg fun _ _ ↦ polyWeightBound_nonneg _ 1 (zero_le_one.trans hR))
  have hpx_le : ‖px_B‖ ≤ R := (pi_norm_le_iff_of_nonneg (zero_le_one.trans hR)).2 fun j ↦ by
    rw [norm_algebraMap_isom]; linarith [norm_le_pi_norm px j]
  have hpz_le : ‖pz_B‖ ≤ R := (pi_norm_le_iff_of_nonneg (zero_le_one.trans hR)).2 fun i ↦ by
    rw [norm_algebraMap_isom]; linarith [norm_le_pi_norm pz i]
  have ht_le : ‖t‖ ≤ r₀ := (pi_norm_le_iff_of_nonneg hr₀.le).2 ht
  have ht_sum : ‖Sum.elim t (0 : Fin m → B)‖ ≤ r₀ :=
    (pi_norm_le_iff_of_nonneg hr₀.le).2 <| by rintro (k | k) <;> simp [ht, hr₀.le]
  have ht_R : ‖Sum.elim t (0 : Fin m → B)‖ ≤ R := ht_sum.trans (hr₀1.trans hR)
  have hpt_le : ‖Sum.elim px_B pz_B‖ ≤ R := (pi_norm_le_iff_of_nonneg (zero_le_one.trans hR)).2 <| by
    rintro (j | i)
    · exact (norm_le_pi_norm px_B j).trans hpx_le
    · exact (norm_le_pi_norm pz_B i).trans hpz_le
  have hsh : Sum.elim (px_B + t) pz_B = Sum.elim px_B pz_B + Sum.elim t (0 : Fin m → B) := by
    ext (j | k) <;> simp
  have hcompB : (algebraMap K B).comp (aeval (R := K) (Sum.elim px pz)).toRingHom =
      (aeval (Sum.elim px_B pz_B)).toRingHom := by
    apply MvPolynomial.ringHom_ext (fun a ↦ by simp)
    rintro (j | k) <;> simp [px_B, pz_B]
  have hx_le : ‖px_B + t‖ ≤ R := (pi_norm_add_le_max _ _).trans (max_le hpx_le (ht_le.trans (hr₀1.trans hR)))
  have hJinv_B : matNorm Jinv_B ≤ matNorm Jinv := matNorm_le_of_forall_le (matNorm_nonneg Jinv) fun i j ↦ by
    simpa [Jinv_B, norm_algebraMap_isom] using norm_entry_le_matNorm Jinv i j
  have hres_B : ∀ i : Fin m, ‖aeval (Sum.elim (px_B + t) pz_B) (P i)‖ ≤ δ_res := fun i ↦ by
    have hp0 : aeval (Sum.elim px_B pz_B) (P i) = 0 := by
      have h0 : algebraMap K B (aeval (R := K) (Sum.elim px pz) (P i)) = 0 := by rw [hp_sol i, map_zero]
      rw [← h0]
      exact (congrArg (fun f : MvPolynomial (Fin g ⊕ Fin m) K →+* B ↦ f (P i)) hcompB).symm
    rw [hsh, ← sub_zero (aeval (Sum.elim px_B pz_B + Sum.elim t 0) (P i)), ← hp0]
    have hbd := norm_aeval_shift_sub_le (P i) hR (Sum.elim px_B pz_B) (Sum.elim t 0) hpt_le ht_R
    have hwt : polyWeightBound (polyShiftDiff (P i)) 1 R ≤ C_err :=
      (Finset.single_le_sum (fun k _ ↦ polyWeightBound_nonneg (polyShiftDiff (P k)) 1 (zero_le_one.trans hR))
        (Finset.mem_univ i)).trans (le_add_of_nonneg_left (sysTaylorConst_nonneg P (zero_le_one.trans hR)))
    exact hbd.trans ((mul_le_mul hwt ht_sum (norm_nonneg _) hCerr_nn).trans hr₀_res)
  have hjac_B : matNorm (Jinv_B * (Matrix.of fun i j : Fin m ↦
      aeval (Sum.elim (px_B + t) pz_B) (pderiv (Sum.inr j) (P i))) - 1) < 1 := by
    let J₀ : Matrix (Fin m) (Fin m) K := Matrix.of fun i j ↦ aeval (Sum.elim px pz) (pderiv (.inr j) (P i))
    let J_B := Matrix.of fun i j : Fin m ↦ aeval (Sum.elim (px_B + t) pz_B) (pderiv (Sum.inr j) (P i))
    let J₀_B := (algebraMap K B).mapMatrix J₀
    have hJinv_id : Jinv_B * J₀_B = 1 := by
      rw [← map_mul ((algebraMap K B).mapMatrix) Jinv J₀, hJinv_mul, map_one ((algebraMap K B).mapMatrix)]
    have hdiff : Jinv_B * J_B - 1 = Jinv_B * (J_B - J₀_B) := by rw [Matrix.mul_sub, hJinv_id]
    have hmat : matNorm (J_B - J₀_B) ≤ C_err * r₀ := by
      refine matNorm_le_of_forall_le (mul_nonneg hCerr_nn hr₀.le) fun i j ↦ ?_
      have hJ₀_eq : J₀_B i j = aeval (Sum.elim px_B pz_B) (pderiv (.inr j) (P i)) := by
        simpa [J₀_B, J₀] using congrArg (fun f : MvPolynomial (Fin g ⊕ Fin m) K →+* B ↦
          f (pderiv (.inr j) (P i))) hcompB
      rw [Matrix.sub_apply, hJ₀_eq]; dsimp only [J_B]; rw [Matrix.of_apply, hsh]
      have hbd := norm_aeval_shift_sub_le (pderiv (.inr j) (P i)) hR (Sum.elim px_B pz_B) (Sum.elim t 0) hpt_le ht_R
      have hwt : polyWeightBound (polyShiftDiff (pderiv (.inr j) (P i))) 1 R ≤ C_err := by
        let a : Fin m → ℝ := fun k ↦ polyWeightBound (polyTaylorRem (P k)) 2 R
        let b : Fin m → Fin m → ℝ := fun k l ↦ polyWeightBound (polyShiftDiff (pderiv (.inr l) (P k))) 1 R
        have hb (k l : Fin m) : 0 ≤ b k l := polyWeightBound_nonneg _ 1 (zero_le_one.trans hR)
        have ha (k : Fin m) : 0 ≤ a k := polyWeightBound_nonneg _ 2 (zero_le_one.trans hR)
        have h1 : b i j ≤ sysTaylorConst P R :=
          (Finset.single_le_sum (fun l _ ↦ hb i l) (Finset.mem_univ j)).trans
            ((le_add_of_nonneg_left (ha i)).trans
              (Finset.single_le_sum (fun k _ ↦ add_nonneg (ha k) (Finset.sum_nonneg fun l _ ↦ hb k l)) (Finset.mem_univ i)))
        exact h1.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ polyWeightBound_nonneg _ 1 (zero_le_one.trans hR)))
      exact hbd.trans (mul_le_mul hwt ht_sum (norm_nonneg _) hCerr_nn)
    rw [hdiff]
    exact (matNorm_mul_le Jinv_B (J_B - J₀_B)).trans_lt
      ((mul_le_mul hJinv_B hmat (matNorm_nonneg _) (matNorm_nonneg Jinv)).trans_lt hr₀_jac)
  exact ⟨hx_le, hpz_le, hJinv_B, hjac_B, hres_B⟩

/-- **Analytic polydisc parameterization around a `K`-point**: given a `K`-rational point `p : S →ₐ[K] K`
on a `StandardSmoothChart K S g m`, there exist `r₀, δ_rad > 0` and restricted power series `Z_i`
in `g` variables of radius `r₀` with `constantCoeff (Z_i) = p (z_i)` that functorially evaluate to
the unique Hensel lift `φ_t : S →ₐ[K] B` for every complete ultrametric Banach `K`-algebra `B` and
every `t : Fin g → B` with `‖t j‖ ≤ r₀`. -/
theorem exists_polydisc_param
    {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {S : Type*} [CommRing S] [Algebra K S] {g m : ℕ} (C : StandardSmoothChart K S g m)
    (p : S →ₐ[K] K) :
    ∃ (r₀ δ_rad : ℝ) (_ : 0 < r₀) (_ : 0 < δ_rad)
      (Z : Fin m → MvPowerSeries.IsRestricted.subring (R := K) (fun _ : Fin g ↦ r₀)),
      (∀ i : Fin m, MvPowerSeries.constantCoeff (Z i : MvPowerSeries (Fin g) K) =
        p (C.evalHom (.X (.inr i)))) ∧
      ∀ {B : Type*} [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B]
        [CompleteSpace B] [NormedAlgebra K B]
        (t : Fin g → B) (ht : ∀ j : Fin g, ‖t j‖ ≤ r₀),
        let eval_t : MvPowerSeries.IsRestricted.subring (R := K) (fun _ : Fin g ↦ r₀) →+* B :=
          MvPowerSeries.restrictedEval₂ (algebraMap K B) t
            (fun a ↦ (norm_algebraMap_isom a).le) ht
        ∃ φ : S →ₐ[K] B,
          (∀ j : Fin g, φ (C.evalHom (.X (.inl j))) =
            algebraMap K B (p (C.evalHom (.X (.inl j)))) + t j) ∧
          (∀ i : Fin m, φ (C.evalHom (.X (.inr i))) = eval_t (Z i)) ∧
          (∀ i : Fin m, ‖φ (C.evalHom (.X (.inr i))) -
            algebraMap K B (p (C.evalHom (.X (.inr i))))‖ ≤ δ_rad) ∧
          (∀ φ' : S →ₐ[K] B,
            (∀ j : Fin g, φ' (C.evalHom (.X (.inl j))) =
              algebraMap K B (p (C.evalHom (.X (.inl j)))) + t j) →
            (∀ i : Fin m, ‖φ' (C.evalHom (.X (.inr i))) -
              algebraMap K B (p (C.evalHom (.X (.inr i))))‖ ≤ δ_rad) →
            φ' = φ) := by
  let px : Fin g → K := fun j ↦ p (C.evalHom (.X (.inl j)))
  let pz : Fin m → K := fun i ↦ p (C.evalHom (.X (.inr i)))
  have hcomp : p.comp C.evalHom = aeval (Sum.elim px pz) := by
    apply MvPolynomial.algHom_ext; rintro (j | i) <;> simp [px, pz]
  have hp_sol (i : Fin m) : aeval (Sum.elim px pz) (C.P i) = 0 := by
    have hker : C.evalHom (C.P i) = 0 := RingHom.mem_ker.mp (C.ker_eq ▸ Ideal.subset_span ⟨i, rfl⟩)
    rw [← hcomp, AlgHom.comp_apply, hker, map_zero]
  let J₀ : Matrix (Fin m) (Fin m) K := Matrix.of fun i j ↦ aeval (Sum.elim px pz) (pderiv (.inr j) (C.P i))
  have hJdet : IsUnit J₀.det := by
    have heq : J₀ = p.toRingHom.mapMatrix (C.evalHom.toRingHom.mapMatrix
        (Matrix.of fun i j ↦ pderiv (.inr j) (C.P i))) := by
      ext i j; simp [J₀, ← AlgHom.comp_apply, hcomp]
    have hd : J₀.det = p (C.evalHom (Matrix.of fun i j ↦ pderiv (.inr j) (C.P i)).det) := by
      rw [heq, ← RingHom.map_det, ← RingHom.map_det]; rfl
    rw [hd]; exact C.jacDet_isUnit.map p
  let Jinv : Matrix (Fin m) (Fin m) K := J₀⁻¹
  have hJinv_mul : Jinv * J₀ = 1 := Matrix.nonsing_inv_mul J₀ hJdet
  let R : ℝ := max 1 (max ‖px‖ ‖pz‖) + 1
  have hR : 1 ≤ R := by linarith [le_max_left 1 (max ‖px‖ ‖pz‖)]
  let M_J : ℝ := matNorm Jinv
  have hMJ_nn : 0 ≤ M_J := matNorm_nonneg Jinv
  let δ_res : ℝ := chartDeltaRes C.P R M_J
  let δ_rad : ℝ := chartDeltaRad C.P R M_J
  have hδ_res : 0 < δ_res := chartDeltaRes_pos C.P R M_J
  have hδ_rad : 0 < δ_rad := chartDeltaRad_pos C.P R M_J
  let C_err : ℝ := sysTaylorConst C.P R + ∑ i : Fin m, polyWeightBound (polyShiftDiff (C.P i)) 1 R
  have hCerr_nn : 0 ≤ C_err := add_nonneg (sysTaylorConst_nonneg C.P (zero_le_one.trans hR))
    (Finset.sum_nonneg fun _ _ ↦ polyWeightBound_nonneg _ 1 (zero_le_one.trans hR))
  let r₀ : ℝ := min 1 (min (δ_res / (C_err + 1)) (1 / (2 * (M_J + 1) * (C_err + 1))))
  have hr₀ : 0 < r₀ := by positivity
  have hr₀_le_one : r₀ ≤ 1 := min_le_left _ _
  have hr₀_res : C_err * r₀ ≤ δ_res := by
    have h1 : r₀ ≤ δ_res / (C_err + 1) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : C_err * r₀ ≤ C_err * (δ_res / (C_err + 1)) := mul_le_mul_of_nonneg_left h1 hCerr_nn
    have h3 : C_err / (C_err + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    calc C_err * r₀ ≤ C_err * (δ_res / (C_err + 1)) := h2
      _ = (C_err / (C_err + 1)) * δ_res := by ring
      _ ≤ 1 * δ_res := mul_le_mul_of_nonneg_right h3 hδ_res.le
      _ = δ_res := one_mul _
  have hr₀_jac : M_J * (C_err * r₀) < 1 := by
    have h1 : r₀ ≤ 1 / (2 * (M_J + 1) * (C_err + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : M_J * (C_err * r₀) ≤ (M_J * C_err) / (2 * (M_J + 1) * (C_err + 1)) := by
      calc M_J * (C_err * r₀) ≤ M_J * (C_err * (1 / (2 * (M_J + 1) * (C_err + 1)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hCerr_nn) hMJ_nn
        _ = (M_J * C_err) / (2 * (M_J + 1) * (C_err + 1)) := by ring
    have h3 : (M_J * C_err) / (2 * (M_J + 1) * (C_err + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) zero_lt_two]
      nlinarith [hMJ_nn, hCerr_nn]
    linarith
  have hRpx : ‖px‖ + 1 ≤ R := by linarith [le_max_left ‖px‖ ‖pz‖, le_max_right 1 (max ‖px‖ ‖pz‖)]
  have hRpz : ‖pz‖ + 1 ≤ R := by linarith [le_max_right ‖px‖ ‖pz‖, le_max_right 1 (max ‖px‖ ‖pz‖)]
  have hr₀_fact : Fact (0 < r₀) := ⟨hr₀⟩
  let B₀ := MvPowerSeries.IsRestricted.subring (R := K) (fun _ : Fin g ↦ r₀)
  let t₀ : Fin g → B₀ := fun j ↦ ⟨MvPowerSeries.X j, MvPowerSeries.isRestricted_monomial _ (Finsupp.single j 1) 1⟩
  have ht₀ : ∀ j : Fin g, ‖t₀ j‖ ≤ r₀ := fun j ↦ by
    dsimp only [t₀, B₀]; rw [MvPowerSeries.norm_X]
  obtain ⟨hx₀, hz₀, hJ₀, hjac₀, hres₀⟩ :=
    approx_at_shift C.P px pz hp_sol Jinv hJinv_mul hR hRpx hRpz hr₀ hr₀_le_one hr₀_res hr₀_jac t₀ ht₀
  obtain ⟨Φ₀, hΦ₀_x, hΦ₀_z, -, -⟩ :=
    existsUnique_algHom_of_approx_at C R M_J hR _ _ _ hx₀ hz₀ hJ₀ hjac₀ hres₀
  let Z : Fin m → B₀ := fun i ↦ Φ₀ (C.evalHom (.X (.inr i)))
  have hZ_cc : ∀ i : Fin m, MvPowerSeries.constantCoeff (Z i : MvPowerSeries (Fin g) K) = pz i := by
    intro i
    let eval_0 : B₀ →+* K := MvPowerSeries.restrictedEval₂ (RingHom.id K) (0 : Fin g → K)
      (fun _ ↦ le_rfl) (fun _ ↦ by simpa using hr₀.le)
    let φ₀ : S →ₐ[K] K :=
      { eval_0.comp Φ₀.toRingHom with
        commutes' := fun a ↦ by
          change eval_0 (Φ₀ (algebraMap K S a)) = a
          rw [Φ₀.commutes]; dsimp only [eval_0, B₀]; simp }
    have h0_le : ∀ j : Fin g, ‖(0 : K)‖ ≤ r₀ := fun _ ↦ by simpa using hr₀.le
    obtain ⟨hxK, hzK, hJK, hjacK, hresK⟩ :=
      approx_at_shift C.P px pz hp_sol Jinv hJinv_mul hR hRpx hRpz hr₀ hr₀_le_one hr₀_res hr₀_jac (0 : Fin g → K) h0_le
    obtain ⟨φ_K, -, -, -, huniq_K⟩ :=
      existsUnique_algHom_of_approx_at C R M_J hR _ _ _ hxK hzK hJK hjacK hresK
    have hp_eq : p = φ_K := huniq_K p (fun j ↦ by simp [px]) (fun k ↦ by simp [pz]; exact hδ_rad.le)
    have hφ₀_eq : φ₀ = φ_K := huniq_K φ₀
      (fun j ↦ by
        change eval_0 (Φ₀ (C.evalHom (.X (.inl j)))) = px j + 0
        rw [hΦ₀_x j, Pi.add_apply, map_add]; dsimp only [eval_0, t₀, B₀]; simp)
      (fun k ↦ by
        have h1 : φ₀ (C.evalHom (.X (.inr k))) - algebraMap K K (pz k) =
            eval_0 (Φ₀ (C.evalHom (.X (.inr k))) - algebraMap K B₀ (pz k)) := by
          change eval_0 (Φ₀ (C.evalHom (.X (.inr k)))) - pz k = _
          rw [map_sub]; dsimp only [eval_0, B₀]; simp
        rw [h1]
        exact (MvPowerSeries.norm_restrictedEval₂_le (RingHom.id K) (0 : Fin g → K)
          (fun _ ↦ le_rfl) h0_le _).trans (hΦ₀_z k))
    have hval := congrArg (fun f : S →ₐ[K] K ↦ f (C.evalHom (.X (.inr i)))) (hφ₀_eq.trans hp_eq.symm)
    simpa [φ₀, eval_0, Z, pz, restrictedEval₂_zero r₀ hr₀] using hval
  refine ⟨r₀, δ_rad, hr₀, hδ_rad, Z, hZ_cc, ?_⟩
  intro B _ _ _ _ _ t ht eval_t
  obtain ⟨hxB, hzB, hJB, hjacB, hresB⟩ :=
    approx_at_shift C.P px pz hp_sol Jinv hJinv_mul hR hRpx hRpz hr₀ hr₀_le_one hr₀_res hr₀_jac t ht
  obtain ⟨_, -, -, -, huniq_B⟩ :=
    existsUnique_algHom_of_approx_at C R M_J hR _ _ _ hxB hzB hJB hjacB hresB
  let φ_eval : S →ₐ[K] B :=
    { eval_t.comp Φ₀.toRingHom with
      commutes' := fun a ↦ by
        change eval_t (Φ₀ (algebraMap K S a)) = algebraMap K B a
        rw [Φ₀.commutes]; dsimp only [eval_t, B₀]; simp }
  have hφ_x : ∀ j : Fin g, φ_eval (C.evalHom (.X (.inl j))) = algebraMap K B (px j) + t j := fun j ↦ by
    change eval_t (Φ₀ (C.evalHom (.X (.inl j)))) = algebraMap K B (px j) + t j
    rw [hΦ₀_x j, Pi.add_apply, map_add]; dsimp only [eval_t, t₀, B₀]; simp
  have hφ_z_rad : ∀ i : Fin m, ‖φ_eval (C.evalHom (.X (.inr i))) - algebraMap K B (pz i)‖ ≤ δ_rad := fun i ↦ by
    have h1 : φ_eval (C.evalHom (.X (.inr i))) - algebraMap K B (pz i) =
        eval_t (Φ₀ (C.evalHom (.X (.inr i))) - algebraMap K B₀ (pz i)) := by
      change eval_t (Φ₀ (C.evalHom (.X (.inr i)))) - algebraMap K B (pz i) = _
      rw [map_sub]; dsimp only [eval_t, B₀]; simp
    rw [h1]
    exact (MvPowerSeries.norm_restrictedEval₂_le (algebraMap K B) t (fun a ↦ (norm_algebraMap_isom a).le) ht _).trans
      (hΦ₀_z i)
  refine ⟨φ_eval, hφ_x, fun i ↦ rfl, hφ_z_rad, fun φ' hφ'x hφ'z ↦ ?_⟩
  exact (huniq_B φ' hφ'x hφ'z).trans (huniq_B φ_eval hφ_x hφ_z_rad).symm

end Lib.AlgebraicGeometry.Degeneration
