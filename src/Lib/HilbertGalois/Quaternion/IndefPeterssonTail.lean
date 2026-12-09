module

public import Lib.HilbertGalois.Quaternion.IndefCompactQuot
public import Lib.HilbertGalois.Quaternion.IndefQuatHecke
public import Lib.HilbertGalois.Quaternion.IndefWeightInner
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Lib.HilbertGalois.Quaternion.IndefPoincarePairing
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open Complex MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- **Compact Shimura-curve Bergman–Poincaré trace formula** (for general `D.IsIndefiniteCurveQuat τ₀`,
general `w` with `3 ≤ w.k τ₀`, `∀ τ, 2 ≤ w.k τ`, constant central weight `2 detPow + k = k₀`, and
compact open `K`). -/
theorem trace_indefConvOp_eq_bergmanIntegral (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (w : QuatWeight F) (hw : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw₀ : 3 ≤ w.k τ₀) (k₀ : ℤ) (hconst : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = k₀)
    (K : Subgroup D.QuatAdelic) (hopen : IsOpen (K : Set D.QuatAdelic))
    (hcpt : IsCompact (K : Set D.QuatAdelic))
    (hZ : IndefCentralCompat D τ₀ w K)
    {φ : D.QuatAdelic → ℂ} (hφ : IsQuatTestFn D K φ) :
    haveI : FiniteDimensional ℂ (IndefQuatForms D τ₀ hsplit w K) :=
      finiteDimensional_indefQuatForms D τ₀ hsplit hcurve hg w K hopen hcpt
    ∃ (μ_q : IndefDoubleCoset D τ₀ K → Measure UpperHalfPlane),
      (∀ (q : IndefDoubleCoset D τ₀ K) (G : UpperHalfPlane → ℂ),
        Integrable G (volume : Measure UpperHalfPlane) →
        ∫ z : UpperHalfPlane,
          (∑' δ : D.indefCosetStab τ₀ K q.out ⧸
              (D.indefCenterUnitsIn τ₀ K).subgroupOf (D.indefCosetStab τ₀ K q.out),
            G ((D.toGL2Real τ₀ hsplit δ.out.1.1) • z)) ∂(μ_q q) =
          ∫ z : UpperHalfPlane, G z ∂(volume : Measure UpperHalfPlane)) ∧
      LinearMap.trace ℂ (IndefQuatForms D τ₀ hsplit w K)
        ((indefConvLin D τ₀ w K hφ).restrict
          (fun _ hf ↦ indefConvOp_mem_indefQuatForms D τ₀ hsplit w K hφ hf)) =
      ∑' q : IndefDoubleCoset D τ₀ K,
        ∫ z : UpperHalfPlane,
          (∑' γ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K,
            indefBergmanDiagTerm D τ₀ hsplit w φ q.out γ.out z) ∂(μ_q q) := by
  classical
  have : Finite (IndefDoubleCoset D τ₀ K) := finite_indefDoubleCoset D τ₀ hcurve hg K hopen
  let _ : Fintype (IndefDoubleCoset D τ₀ K) := Fintype.ofFinite _
  refine ⟨indefQuotMeasure D τ₀ hsplit K,
    fun q G hG ↦ (orbitMeasure_unfold_uhp D τ₀ hsplit hcurve hg K hopen hcpt q hG).2.2, ?_⟩
  let V := IndefQuatForms D τ₀ hsplit w K
  have : FiniteDimensional ℂ V :=
    finiteDimensional_indefQuatForms D τ₀ hsplit hcurve hg w K hopen hcpt
  let core := indefPeterssonCore D τ₀ hsplit hcurve hg w hw k₀ hconst K hopen hcpt
  let _ : NormedAddCommGroup V := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore core.toCore
  let Tφ0 : Module.End ℂ V :=
    (indefConvLin D τ₀ w K hφ).restrict (fun _ hf ↦ indefConvOp_mem_indefQuatForms D τ₀ hsplit w K hφ hf)
  let Tφ : Module.End ℂ V := Tφ0
  let b : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V := stdOrthonormalBasis ℂ V
  have htr : LinearMap.trace ℂ V Tφ = ∑ i : Fin (Module.finrank ℂ V), inner ℂ (b i) (Tφ (b i)) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis Tφ, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply, b.repr_apply_apply]
  have hdiag (q' : IndefDoubleCoset D τ₀ K) (z : UpperHalfPlane) :
      (∑ i : Fin (Module.finrank ℂ V), peterssonIntegrandIndef D τ₀ w k₀ (b i).1 (Tφ (b i)).1 z q'.out) =
        ∑' γ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K,
          indefBergmanDiagTerm D τ₀ hsplit w φ q'.out γ.out z := by
    have hα_term (α : IndefWeightIdx τ₀ w) :
        (∑ i : Fin (Module.finrank ℂ V),
            conj (indefWeightInner D τ₀ w (indefWeightBasis D τ₀ w α) ((b i).1 z q'.out)) *
              indefWeightInner D τ₀ w (indefWeightBasis D τ₀ w α) ((Tφ (b i)).1 z q'.out)) =
          conj (indefWeightInner D τ₀ w (indefWeightBasis D τ₀ w α)
            (poincareIndefVec D τ₀ hsplit w k₀ K φ q'.out z α z q'.out)) := by
      let g_α : V :=
        ⟨poincareIndefVec D τ₀ hsplit w k₀ K φ q'.out z α,
          poincareIndefVec_mem D τ₀ hsplit hcurve hg w hw hw₀ k₀ hconst K hopen hcpt hZ hφ q'.out z α⟩
      let ev_α : V →ₗ[ℂ] ℂ :=
        { toFun := fun f ↦ indefWeightInner D τ₀ w (indefWeightBasis D τ₀ w α) (f.1 z q'.out)
          map_add' := fun f₁ f₂ ↦ by
            simp only [indefWeightInner, Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c f ↦ by
            simp only [indefWeightInner, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
              Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring }
      have hpair (i : Fin (Module.finrank ℂ V)) :
          indefWeightInner D τ₀ w (indefWeightBasis D τ₀ w α) ((Tφ (b i)).1 z q'.out) =
            inner ℂ g_α (b i) := by
        change indefWeightInner D τ₀ w (indefWeightBasis D τ₀ w α)
            (indefConvOp D τ₀ w K φ (b i).1 z q'.out) =
          indefPetersson D τ₀ hsplit w k₀ K g_α (b i)
        exact (poincareIndefVec_pairing D τ₀ hsplit hcurve hg w hw hw₀ k₀ hconst K hopen hcpt hZ hφ
          q' z α (b i).2).symm
      calc ∑ i : Fin (Module.finrank ℂ V),
              conj (indefWeightInner D τ₀ w (indefWeightBasis D τ₀ w α) ((b i).1 z q'.out)) *
                indefWeightInner D τ₀ w (indefWeightBasis D τ₀ w α) ((Tφ (b i)).1 z q'.out)
          = ∑ i : Fin (Module.finrank ℂ V), conj (ev_α (b i)) * conj (inner ℂ (b i) g_α) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hpair i, inner_conj_symm]; rfl
        _ = conj (∑ i : Fin (Module.finrank ℂ V), inner ℂ (b i) g_α * ev_α (b i)) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_mul, mul_comm]
        _ = conj (ev_α (∑ i : Fin (Module.finrank ℂ V), inner ℂ (b i) g_α • b i)) := by
            congr 1; rw [map_sum]; simp only [map_smul, smul_eq_mul]
        _ = conj (ev_α g_α) := by rw [b.sum_repr' g_α]
    have hfin_canc : ((finIdeleNorm (D.adelicNrd q'.out) ^ (k₀ - 2) : ℝ) : ℂ) *
        ((finIdeleNorm (D.adelicNrd q'.out) ^ (2 - k₀) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← zpow_add₀ (finIdeleNorm_pos _).ne',
        show (k₀ - 2) + (2 - k₀) = 0 by ring, zpow_zero, Complex.ofReal_one]
    have hsumm_raw (α : IndefWeightIdx τ₀ w) :
        Summable fun γ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K ↦
          poincareRawTerm D τ₀ hsplit w k₀ φ q'.out q'.out z α γ.out z :=
      Summable.of_norm (poincare_summable D τ₀ hsplit hcurve hg w hw hw₀ k₀ hconst K hopen hcpt hφ
        q'.out q' z z α)
    have hsumm_inner (α : IndefWeightIdx τ₀ w) :
        Summable fun γ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K ↦
          indefWeightInner D τ₀ w (indefWeightBasis D τ₀ w α)
            (poincareRawTerm D τ₀ hsplit w k₀ φ q'.out q'.out z α γ.out z) := by
      refine Summable.of_norm ?_
      let D_sum : ℝ := ∑ idx : IndefWeightIdx τ₀ w, indefWeightDiag D τ₀ w idx
      have hD_nn : 0 ≤ D_sum := Finset.sum_nonneg fun idx _ ↦ (indefWeightDiag_pos D τ₀ w idx).le
      refine ((poincare_summable D τ₀ hsplit hcurve hg w hw hw₀ k₀ hconst K hopen hcpt hφ
          q'.out q' z z α).mul_left (D_sum * ‖indefWeightBasis D τ₀ w α‖)).of_nonneg_of_le
          (fun _ ↦ norm_nonneg _) fun γ ↦ ?_
      calc ‖∑ idx, (indefWeightDiag D τ₀ w idx : ℂ) * conj (indefWeightBasis D τ₀ w α idx) *
              poincareRawTerm D τ₀ hsplit w k₀ φ q'.out q'.out z α γ.out z idx‖
          ≤ ∑ idx, ‖(indefWeightDiag D τ₀ w idx : ℂ) * conj (indefWeightBasis D τ₀ w α idx) *
              poincareRawTerm D τ₀ hsplit w k₀ φ q'.out q'.out z α γ.out z idx‖ := norm_sum_le _ _
        _ ≤ ∑ idx, indefWeightDiag D τ₀ w idx *
              (‖indefWeightBasis D τ₀ w α‖ * ‖poincareRawTerm D τ₀ hsplit w k₀ φ q'.out q'.out z α γ.out z‖) :=
            Finset.sum_le_sum fun idx _ ↦ by
              rw [norm_mul, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (indefWeightDiag_pos D τ₀ w idx).le, Complex.norm_conj, mul_assoc]
              exact mul_le_mul_of_nonneg_left (mul_le_mul (norm_le_pi_norm _ idx) (norm_le_pi_norm _ idx)
                (norm_nonneg _) (norm_nonneg _)) (indefWeightDiag_pos D τ₀ w idx).le
        _ = D_sum * ‖indefWeightBasis D τ₀ w α‖ *
              ‖poincareRawTerm D τ₀ hsplit w k₀ φ q'.out q'.out z α γ.out z‖ := by
            rw [← Finset.sum_mul]; ring
    have hconj_expand (α : IndefWeightIdx τ₀ w) :
        conj (indefWeightInner D τ₀ w (indefWeightBasis D τ₀ w α)
            (poincareIndefVec D τ₀ hsplit w k₀ K φ q'.out z α z q'.out)) =
          ∑' γ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K,
            ((finIdeleNorm (D.adelicNrd q'.out) ^ (2 - k₀) : ℝ) : ℂ) *
              φ (q'.out⁻¹ * D.diagEmb γ.out.1 * q'.out) *
              (((w.k τ₀ : ℝ) - 1) / (4 * Real.pi) : ℂ) *
              ((realEmb τ₀ (D.nrd γ.out.1.val) : ℂ) ^ ((w.k τ₀ : ℤ) + w.detPow τ₀ - 1)) *
              conj ((UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit γ.out.1) z) ^ (-(w.k τ₀ : ℤ))) *
              bergmanFactor1D (w.k τ₀) z ((D.toGL2Real τ₀ hsplit γ.out.1) • z) *
              indefWeightInner D τ₀ w (indefWeightBasis D τ₀ w α)
                (D.indefWeightRep τ₀ w γ.out.1 (indefWeightBasis D τ₀ w α)) := by
      rw [poincareIndefVec_eval D τ₀ hsplit hcurve hg w hw hw₀ k₀ hconst K hopen hcpt hZ hφ
          q'.out z α q' z,
        poincareIndefComp, indefWeightInner_conj_symm,
        indefWeightInner_tsum_left D τ₀ w _ (hsumm_raw α)]
      refine tsum_congr fun γ ↦ ?_
      rw [← indefWeightInner_conj_symm]
      have hlin_smul : ∀ (s : ℂ) (u v : IndefWeightSpace F τ₀ w),
          indefWeightInner D τ₀ w u (s • v) = s * indefWeightInner D τ₀ w u v := by
        intro s u v; simp only [indefWeightInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
      have hrep_inner : conj (indefWeightInner D τ₀ w (indefWeightBasis D τ₀ w α)
            (D.indefWeightRep τ₀ w γ.out.1⁻¹ (indefWeightBasis D τ₀ w α))) *
            (indefWeightScale D τ₀ w γ.out.1 : ℂ) =
          indefWeightInner D τ₀ w (indefWeightBasis D τ₀ w α)
            (D.indefWeightRep τ₀ w γ.out.1 (indefWeightBasis D τ₀ w α)) := by
        rw [indefWeightInner_conj_symm, mul_comm]
        have hrep := indefWeightInner_rep D τ₀ hcurve w hw γ.out.1
          (D.indefWeightRep τ₀ w γ.out.1⁻¹ (indefWeightBasis D τ₀ w α)) (indefWeightBasis D τ₀ w α)
        rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one] at hrep
        rw [show (1 : IndefWeightSpace F τ₀ w →ₗ[ℂ] IndefWeightSpace F τ₀ w) _ = _ from rfl] at hrep
        exact hrep.symm
      dsimp only [poincareRawTerm]
      change conj (indefWeightInner D τ₀ w (indefWeightBasis D τ₀ w α) _) = _
      rw [hlin_smul, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_conj, ← hrep_inner]
      ring
    have hsumm_diag (α : IndefWeightIdx τ₀ w) :
        Summable fun γ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K ↦
          ((finIdeleNorm (D.adelicNrd q'.out) ^ (2 - k₀) : ℝ) : ℂ) *
            φ (q'.out⁻¹ * D.diagEmb γ.out.1 * q'.out) *
            (((w.k τ₀ : ℝ) - 1) / (4 * Real.pi) : ℂ) *
            ((realEmb τ₀ (D.nrd γ.out.1.val) : ℂ) ^ ((w.k τ₀ : ℤ) + w.detPow τ₀ - 1)) *
            conj ((UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit γ.out.1) z) ^ (-(w.k τ₀ : ℤ))) *
            bergmanFactor1D (w.k τ₀) z ((D.toGL2Real τ₀ hsplit γ.out.1) • z) *
            indefWeightInner D τ₀ w (indefWeightBasis D τ₀ w α)
              (D.indefWeightRep τ₀ w γ.out.1 (indefWeightBasis D τ₀ w α)) := by
      have h1 := ((hsumm_inner α).map Complex.conjCLE Complex.conjCLE.continuous)
      refine h1.congr fun γ ↦ ?_
      have hlin_smul : ∀ (s : ℂ) (u v : IndefWeightSpace F τ₀ w),
          indefWeightInner D τ₀ w u (s • v) = s * indefWeightInner D τ₀ w u v := by
        intro s u v; simp only [indefWeightInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
      have hrep_inner : conj (indefWeightInner D τ₀ w (indefWeightBasis D τ₀ w α)
            (D.indefWeightRep τ₀ w γ.out.1⁻¹ (indefWeightBasis D τ₀ w α))) *
            (indefWeightScale D τ₀ w γ.out.1 : ℂ) =
          indefWeightInner D τ₀ w (indefWeightBasis D τ₀ w α)
            (D.indefWeightRep τ₀ w γ.out.1 (indefWeightBasis D τ₀ w α)) := by
        rw [indefWeightInner_conj_symm, mul_comm]
        have hrep := indefWeightInner_rep D τ₀ hcurve w hw γ.out.1
          (D.indefWeightRep τ₀ w γ.out.1⁻¹ (indefWeightBasis D τ₀ w α)) (indefWeightBasis D τ₀ w α)
        rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one] at hrep
        rw [show (1 : IndefWeightSpace F τ₀ w →ₗ[ℂ] IndefWeightSpace F τ₀ w) _ = _ from rfl] at hrep
        exact hrep.symm
      change Complex.conjCLE (indefWeightInner D τ₀ w (indefWeightBasis D τ₀ w α)
        (poincareRawTerm D τ₀ hsplit w k₀ φ q'.out q'.out z α γ.out z)) = _
      dsimp only [poincareRawTerm]
      rw [hlin_smul, Complex.conjCLE_apply, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_conj,
        ← hrep_inner]
      ring
    calc ∑ i : Fin (Module.finrank ℂ V), peterssonIntegrandIndef D τ₀ w k₀ (b i).1 (Tφ (b i)).1 z q'.out
        = ((finIdeleNorm (D.adelicNrd q'.out) ^ (k₀ - 2) : ℝ) : ℂ) *
            (∑ i : Fin (Module.finrank ℂ V),
              indefWeightInner D τ₀ w ((b i).1 z q'.out) ((Tφ (b i)).1 z q'.out)) *
            (((z.im : ℝ) ^ (w.k τ₀ : ℕ)) : ℂ) := by
          simp only [peterssonIntegrandIndef, Finset.mul_sum, Finset.sum_mul]
      _ = ((finIdeleNorm (D.adelicNrd q'.out) ^ (k₀ - 2) : ℝ) : ℂ) *
            (∑ α : IndefWeightIdx τ₀ w,
              conj (indefWeightInner D τ₀ w (indefWeightBasis D τ₀ w α)
                (poincareIndefVec D τ₀ hsplit w k₀ K φ q'.out z α z q'.out))) *
            (((z.im : ℝ) ^ (w.k τ₀ : ℕ)) : ℂ) := by
          congr 2
          rw [Finset.sum_congr rfl fun i _ ↦
            (indefWeightInner_sum_basis D τ₀ w ((b i).1 z q'.out) ((Tφ (b i)).1 z q'.out)).symm]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun α _ ↦ hα_term α
      _ = ((finIdeleNorm (D.adelicNrd q'.out) ^ (k₀ - 2) : ℝ) : ℂ) *
            (∑' γ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K,
              ∑ α : IndefWeightIdx τ₀ w,
                ((finIdeleNorm (D.adelicNrd q'.out) ^ (2 - k₀) : ℝ) : ℂ) *
                  φ (q'.out⁻¹ * D.diagEmb γ.out.1 * q'.out) *
                  (((w.k τ₀ : ℝ) - 1) / (4 * Real.pi) : ℂ) *
                  ((realEmb τ₀ (D.nrd γ.out.1.val) : ℂ) ^ ((w.k τ₀ : ℤ) + w.detPow τ₀ - 1)) *
                  conj ((UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit γ.out.1) z) ^ (-(w.k τ₀ : ℤ))) *
                  bergmanFactor1D (w.k τ₀) z ((D.toGL2Real τ₀ hsplit γ.out.1) • z) *
                  indefWeightInner D τ₀ w (indefWeightBasis D τ₀ w α)
                    (D.indefWeightRep τ₀ w γ.out.1 (indefWeightBasis D τ₀ w α))) *
            (((z.im : ℝ) ^ (w.k τ₀ : ℕ)) : ℂ) := by
          simp_rw [hconj_expand]
          rw [← finset_sum_tsum Finset.univ _ fun α _ ↦ hsumm_diag α]
      _ = ∑' γ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K,
            indefBergmanDiagTerm D τ₀ hsplit w φ q'.out γ.out z := by
          rw [← tsum_mul_left, ← tsum_mul_right]
          refine tsum_congr fun γ ↦ ?_
          rw [← Finset.mul_sum, trace_indefWeight_eq]
          simp only [indefBergmanDiagTerm]
          calc ((finIdeleNorm (D.adelicNrd q'.out) ^ (k₀ - 2) : ℝ) : ℂ) *
                (((finIdeleNorm (D.adelicNrd q'.out) ^ (2 - k₀) : ℝ) : ℂ) *
                  φ (q'.out⁻¹ * D.diagEmb γ.out.1 * q'.out) *
                  (((w.k τ₀ : ℝ) - 1) / (4 * Real.pi) : ℂ) *
                  ((realEmb τ₀ (D.nrd γ.out.1.val) : ℂ) ^ ((w.k τ₀ : ℤ) + w.detPow τ₀ - 1)) *
                  conj ((UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit γ.out.1) z) ^ (-(w.k τ₀ : ℤ))) *
                  bergmanFactor1D (w.k τ₀) z ((D.toGL2Real τ₀ hsplit γ.out.1) • z) *
                  LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (D.indefWeightRep τ₀ w γ.out.1)) *
                (((z.im : ℝ) ^ (w.k τ₀ : ℕ)) : ℂ)
              = (((finIdeleNorm (D.adelicNrd q'.out) ^ (k₀ - 2) : ℝ) : ℂ) *
                    ((finIdeleNorm (D.adelicNrd q'.out) ^ (2 - k₀) : ℝ) : ℂ)) *
                  (φ (q'.out⁻¹ * D.diagEmb γ.out.1 * q'.out) *
                    LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (D.indefWeightRep τ₀ w γ.out.1) *
                    (((w.k τ₀ : ℝ) - 1) / (4 * Real.pi) : ℂ) *
                    ((realEmb τ₀ (D.nrd γ.out.1.val) : ℂ) ^ ((w.k τ₀ : ℤ) + w.detPow τ₀ - 1)) *
                    conj ((UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit γ.out.1) z) ^ (-(w.k τ₀ : ℤ))) *
                    bergmanFactor1D (w.k τ₀) z ((D.toGL2Real τ₀ hsplit γ.out.1) • z) *
                    (((z.im : ℝ) ^ (w.k τ₀ : ℕ)) : ℂ)) := by ring
            _ = _ := by rw [hfin_canc, one_mul]
  calc LinearMap.trace ℂ V Tφ0
      = ∑ i : Fin (Module.finrank ℂ V), inner ℂ (b i) (Tφ (b i)) := htr
    _ = ∑ i : Fin (Module.finrank ℂ V), ∑ q' : IndefDoubleCoset D τ₀ K,
          ∫ z : UpperHalfPlane,
            peterssonIntegrandIndef D τ₀ w k₀ (b i).1 (Tφ (b i)).1 z q'.out
            ∂(indefQuotMeasure D τ₀ hsplit K q') := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change indefPetersson D τ₀ hsplit w k₀ K (b i) (Tφ (b i)) = _
        rw [indefPetersson, tsum_fintype]
    _ = ∑ q' : IndefDoubleCoset D τ₀ K, ∫ z : UpperHalfPlane,
          (∑ i : Fin (Module.finrank ℂ V),
            peterssonIntegrandIndef D τ₀ w k₀ (b i).1 (Tφ (b i)).1 z q'.out)
          ∂(indefQuotMeasure D τ₀ hsplit K q') := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q' _ ↦ ?_
        exact (integral_finsetSum Finset.univ fun i _ ↦
          integrable_peterssonIntegrandIndef D τ₀ hsplit hcurve hg w hw k₀ hconst K hopen hcpt
            (b i).2 (Tφ (b i)).2 q').symm
    _ = _ := by
        rw [tsum_fintype]
        exact Finset.sum_congr rfl fun q' _ ↦ integral_congr_ae (ae_of_all _ fun z ↦ hdiag q' z)


end Lib.HilbertGalois
