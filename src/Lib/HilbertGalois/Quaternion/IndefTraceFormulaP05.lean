module

public import Lib.HilbertGalois.Quaternion.IndefWeightInner
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Lib.HilbertGalois.Quaternion.AdelicOrder
import Lib.HilbertGalois.Quaternion.DefiniteStab
import Lib.HilbertGalois.Quaternion.IndefCompactCover
import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP03
import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP04
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open Complex MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate ENNReal Matrix NNReal nonZeroDivisors NumberField

namespace Lib.HilbertGalois.ITF

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma indefBergmanDiagTerm_norm_summable_bound (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (w : QuatWeight F) (hw : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw₀ : 3 ≤ w.k τ₀) (k₀ : ℤ) (hconst : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = k₀)
    (K : Subgroup D.QuatAdelic) (hopen : IsOpen (K : Set D.QuatAdelic))
    (hcpt : IsCompact (K : Set D.QuatAdelic)) (hZ : IndefCentralCompat D τ₀ w K)
    {φ : D.QuatAdelic → ℂ} (hφ : IsQuatTestFn D K φ) (q : IndefDoubleCoset D τ₀ K) :
    ∃ M_q : ℝ, 0 ≤ M_q ∧ ∀ z : UpperHalfPlane,
      Summable (fun γ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K ↦
        ‖indefBergmanDiagTerm D τ₀ hsplit w φ q.out γ.out z‖) ∧
      (∑' γ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K,
        ‖indefBergmanDiagTerm D τ₀ hsplit w φ q.out γ.out z‖) ≤ M_q := by
  classical
  let _ := isTopologicalRing_adelicRing D
  let _ := indefProjGammaAction' D τ₀ hsplit K q.out
  obtain ⟨C, hC_cpt, hC_cov⟩ := exists_compact_indefQuot_cover D τ₀ hsplit hcurve hg K hopen hcpt q.out
  have hC_ne : C.Nonempty := by
    obtain ⟨γ, _, hzC⟩ := hC_cov UpperHalfPlane.I
    exact ⟨_, hzC⟩
  obtain ⟨M_C, hM_C_pos, hM_C⟩ :=
    sum_bergmanFactor1D_pGamma_bound_uniform D τ₀ hsplit hcurve hg K hopen hcpt q hw₀ hC_cpt hC_ne
  let cosetToAdelic : (D.plusGroup τ₀ ⧸ D.indefCosetStab τ₀ K q.out) → D.QuatAdelic ⧸ K :=
    fun c ↦ QuotientGroup.mk (q.out⁻¹ * D.diagEmb c.out.1 * q.out)
  have hcoset_inj : Function.Injective cosetToAdelic := by
    intro c₁ c₂ h
    have hmem : (q.out⁻¹ * D.diagEmb c₁.out.1 * q.out)⁻¹ * (q.out⁻¹ * D.diagEmb c₂.out.1 * q.out) ∈ K :=
      QuotientGroup.eq.mp h
    have heq : (q.out⁻¹ * D.diagEmb c₁.out.1 * q.out)⁻¹ * (q.out⁻¹ * D.diagEmb c₂.out.1 * q.out) =
        q.out⁻¹ * D.diagEmb (c₁.out⁻¹ * c₂.out).1 * q.out := by
      simp only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv]; group
    rw [heq] at hmem
    have hstab : c₁.out⁻¹ * c₂.out ∈ D.indefCosetStab τ₀ K q.out := by
      refine ⟨q.out⁻¹ * D.diagEmb (c₁.out⁻¹ * c₂.out).1 * q.out, hmem, Units.ext ?_⟩
      change (q.out * (q.out⁻¹ * D.diagEmb (c₁.out⁻¹ * c₂.out).1 * q.out) * q.out⁻¹ : D.QuatAdelic).val =
        (D.diagEmb (c₁.out⁻¹ * c₂.out).1 : D.QuatAdelic).val
      group
    rw [← QuotientGroup.out_eq' c₁, ← QuotientGroup.out_eq' c₂]
    exact QuotientGroup.eq.mpr hstab
  have hS_fin : {c : D.plusGroup τ₀ ⧸ D.indefCosetStab τ₀ K q.out |
      φ (q.out⁻¹ * D.diagEmb c.out.1 * q.out) ≠ 0}.Finite := by
    refine (hφ.2.2.preimage hcoset_inj.injOn).subset fun c hc ↦ ?_
    change φ (QuotientGroup.mk (q.out⁻¹ * D.diagEmb c.out.1 * q.out)).out ≠ 0
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K (q.out⁻¹ * D.diagEmb c.out.1 * q.out)
    rwa [hk, hφ.2.1 _ k.2]
  let I := {τ : InfinitePlace F // τ ≠ τ₀}
  let C_rep : ℝ := ∏ τ : I, ((w.k τ.1 : ℝ) - 1)
  let c_k : ℝ := ‖(((w.k τ₀ : ℝ) - 1) / (4 * Real.pi) : ℂ)‖
  let termBound (c : D.plusGroup τ₀ ⧸ D.indefCosetStab τ₀ K q.out) : ℝ :=
    ‖φ (q.out⁻¹ * D.diagEmb c.out.1 * q.out)‖ * C_rep * c_k *
      (finIdeleNorm (D.adelicNrd (D.diagEmb c.out.1))) ^ (-(((k₀ : ℝ) - 2) / 2)) * M_C
  let M_q : ℝ := ∑ c ∈ hS_fin.toFinset, termBound c
  have hterm_eq_coset (c : D.plusGroup τ₀ ⧸ D.indefCosetStab τ₀ K q.out)
      (δ : indefProjGamma' D τ₀ K q.out) (z : UpperHalfPlane) :
      ‖indefBergmanDiagTerm D τ₀ hsplit w φ q.out
          (indefProjGammaCosetEquiv D τ₀ K q.out (c, δ)).out z‖ =
        ‖indefBergmanDiagTerm D τ₀ hsplit w φ q.out (c.out * δ.out.1) z‖ := by
    let γ₀ : D.plusGroup τ₀ := c.out * δ.out.1
    have hγ₀_mk : QuotientGroup.mk (s := D.indefCenterUnitsIn τ₀ K) γ₀ =
        indefProjGammaCosetEquiv D τ₀ K q.out (c, δ) := by
      change _ = indefProjGammaCosetFun D τ₀ K q.out (c, δ)
      induction hδ : δ using QuotientGroup.induction_on with | _ d =>
      dsimp [indefProjGammaCosetFun]
      apply QuotientGroup.eq.mpr
      have hsub : d⁻¹ * δ.out ∈ (D.indefCenterUnitsIn τ₀ K).subgroupOf (D.indefCosetStab τ₀ K q.out) :=
        QuotientGroup.eq.mp (by rw [← hδ, QuotientGroup.out_eq'])
      have hmem : (d.1⁻¹ * δ.out.1) ∈ D.indefCenterUnitsIn τ₀ K :=
        Subgroup.mem_subgroupOf.mp hsub
      have heq : (c.out * δ.out.1)⁻¹ * (c.out * d.1) = (d.1⁻¹ * δ.out.1)⁻¹ := by
        rw [mul_inv_rev, mul_inv_rev, mul_assoc, inv_mul_cancel_left]; rfl
      dsimp [γ₀]
      rw [heq]
      exact (D.indefCenterUnitsIn τ₀ K).inv_mem hmem
    obtain ⟨z_c, hz_c⟩ := QuotientGroup.mk_out_eq_mul (D.indefCenterUnitsIn τ₀ K) γ₀
    rw [← hγ₀_mk, hz_c, indefBergmanDiagTerm_mul_center D τ₀ hsplit w K hZ hφ q.out γ₀ z_c z]
  have hcoset_bound (c : D.plusGroup τ₀ ⧸ D.indefCosetStab τ₀ K q.out)
      (δ : indefProjGamma' D τ₀ K q.out) (z : UpperHalfPlane) :
      ‖indefBergmanDiagTerm D τ₀ hsplit w φ q.out (c.out * δ.out.1) z‖ ≤
        (if φ (q.out⁻¹ * D.diagEmb c.out.1 * q.out) = 0 then 0 else
          ‖φ (q.out⁻¹ * D.diagEmb c.out.1 * q.out)‖ * C_rep * c_k *
            (finIdeleNorm (D.adelicNrd (D.diagEmb c.out.1))) ^ (-(((k₀ : ℝ) - 2) / 2)) *
            (‖bergmanFactor1D (w.k τ₀) ((D.toGL2Real τ₀ hsplit c.out.1)⁻¹ • z) (δ • z)‖ *
              ((D.toGL2Real τ₀ hsplit c.out.1)⁻¹ • z).im ^ ((w.k τ₀ : ℝ) / 2) *
              (δ • z).im ^ ((w.k τ₀ : ℝ) / 2))) := by
    have hδK : q.out⁻¹ * D.diagEmb δ.out.1.1 * q.out ∈ K := by
      obtain ⟨k, hk, hkeq⟩ := δ.out.2
      have : q.out⁻¹ * D.diagEmb δ.out.1.1 * q.out = k := by
        have hk' : q.out * k * q.out⁻¹ = D.diagEmb δ.out.1.1 := hkeq
        rw [← hk']; group
      rwa [this]
    have hφ_eq : φ (q.out⁻¹ * D.diagEmb (c.out * δ.out.1).1 * q.out) =
        φ (q.out⁻¹ * D.diagEmb c.out.1 * q.out) := by
      have heq : q.out⁻¹ * D.diagEmb (c.out.1 * δ.out.1.1) * q.out =
          (q.out⁻¹ * D.diagEmb c.out.1 * q.out) * (q.out⁻¹ * D.diagEmb δ.out.1.1 * q.out) := by
        simp only [map_mul]; group
      change φ (q.out⁻¹ * D.diagEmb (c.out.1 * δ.out.1.1) * q.out) = _
      rw [heq, hφ.2.1 _ hδK]
    split_ifs with hφ0
    · rw [indefBergmanDiagTerm_eq_bergmanDiag1D, hφ_eq, hφ0]; simp
    · have hfin_eq : finIdeleNorm (D.adelicNrd (D.diagEmb (c.out * δ.out.1).1)) =
          finIdeleNorm (D.adelicNrd (D.diagEmb c.out.1)) := by
        let K_q : Subgroup D.QuatAdelic := K.map (MulAut.conj q.out).toMonoidHom
        have hcpt_Kq : IsCompact (K_q : Set D.QuatAdelic) := by
          have : (K_q : Set D.QuatAdelic) = (fun x ↦ q.out * x * q.out⁻¹) '' (K : Set D.QuatAdelic) := by
            ext x; simp [K_q, MulAut.conj_apply]
          rw [this]; exact hcpt.image (by fun_prop)
        have h1 : finIdeleNorm (D.adelicNrd (D.diagEmb δ.out.1.1)) = 1 :=
          finIdeleNorm_adelicNrd_eq_one_of_mem_compact D K_q hcpt_Kq δ.out.2
        change finIdeleNorm (D.adelicNrd (D.diagEmb (c.out.1 * δ.out.1.1))) = _
        rw [map_mul, map_mul, finIdeleNorm_mul, h1, mul_one]
      have hrep := indefWeightRep_trace_norm_le D τ₀ hcurve w hw k₀ hconst (c.out * δ.out.1)
      rw [hfin_eq] at hrep
      have hberg := norm_bergmanDiag1D_mul (w.k τ₀)
        (by rw [toGL2Real_det_eq D τ₀ hsplit]; exact c.out.2)
        (by rw [toGL2Real_det_eq D τ₀ hsplit]; exact δ.out.1.2) z
      have hsmul_δ : (D.toGL2Real τ₀ hsplit δ.out.1.1) • z = δ • z :=
        (indefProjGamma_smul_out' D τ₀ hsplit K q.out δ z).symm
      rw [indefBergmanDiagTerm_eq_bergmanDiag1D, hφ_eq]
      simp only [norm_mul]
      have hdet_n : ‖(((realEmb τ₀ (D.nrd (c.out * δ.out.1).1.val) : ℝ) ^
          (((w.k τ₀ : ℝ) - 2) / 2 + (w.detPow τ₀ : ℝ)) : ℝ) : ℂ)‖ =
          (realEmb τ₀ (D.nrd (c.out * δ.out.1).1.val)) ^
            (((w.k τ₀ : ℝ) - 2) / 2 + (w.detPow τ₀ : ℝ)) := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (c.out * δ.out.1).2.le _)]
      rw [hdet_n, show D.toGL2Real τ₀ hsplit (c.out * δ.out.1).1 =
          D.toGL2Real τ₀ hsplit c.out.1 * D.toGL2Real τ₀ hsplit δ.out.1.1 from map_mul _ _ _,
        hberg, hsmul_δ]
      calc ‖φ (q.out⁻¹ * D.diagEmb c.out.1 * q.out)‖ *
            ‖LinearMap.trace ℂ _ (D.indefWeightRep τ₀ w (c.out * δ.out.1).1)‖ * c_k *
            (realEmb τ₀ (D.nrd (c.out * δ.out.1).1.val)) ^
              (((w.k τ₀ : ℝ) - 2) / 2 + (w.detPow τ₀ : ℝ)) *
            (‖bergmanFactor1D (w.k τ₀) ((D.toGL2Real τ₀ hsplit c.out.1)⁻¹ • z) (δ • z)‖ *
              ((D.toGL2Real τ₀ hsplit c.out.1)⁻¹ • z).im ^ ((w.k τ₀ : ℝ) / 2) *
              (δ • z).im ^ ((w.k τ₀ : ℝ) / 2))
          = ‖φ (q.out⁻¹ * D.diagEmb c.out.1 * q.out)‖ * c_k *
              (‖LinearMap.trace ℂ _ (D.indefWeightRep τ₀ w (c.out * δ.out.1).1)‖ *
                (realEmb τ₀ (D.nrd (c.out * δ.out.1).1.val)) ^
                  (((w.k τ₀ : ℝ) - 2) / 2 + (w.detPow τ₀ : ℝ))) *
              (‖bergmanFactor1D (w.k τ₀) ((D.toGL2Real τ₀ hsplit c.out.1)⁻¹ • z) (δ • z)‖ *
                ((D.toGL2Real τ₀ hsplit c.out.1)⁻¹ • z).im ^ ((w.k τ₀ : ℝ) / 2) *
                (δ • z).im ^ ((w.k τ₀ : ℝ) / 2)) := by ring
        _ ≤ ‖φ (q.out⁻¹ * D.diagEmb c.out.1 * q.out)‖ * c_k *
              (C_rep * (finIdeleNorm (D.adelicNrd (D.diagEmb c.out.1))) ^ (-(((k₀ : ℝ) - 2) / 2))) *
              (‖bergmanFactor1D (w.k τ₀) ((D.toGL2Real τ₀ hsplit c.out.1)⁻¹ • z) (δ • z)‖ *
                ((D.toGL2Real τ₀ hsplit c.out.1)⁻¹ • z).im ^ ((w.k τ₀ : ℝ) / 2) *
                (δ • z).im ^ ((w.k τ₀ : ℝ) / 2)) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrep (by positivity)) (by positivity)
        _ = _ := by ring
  have hM_q_nn : 0 ≤ M_q := Finset.sum_nonneg fun c _ ↦ by
    dsimp [termBound, C_rep, c_k]
    have hC_nn : 0 ≤ ∏ τ : I, ((w.k τ.1 : ℝ) - 1) :=
      Finset.prod_nonneg fun τ _ ↦ by linarith [show (2 : ℝ) ≤ w.k τ.1 from Nat.cast_le.mpr (hw τ.1)]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) hC_nn) (norm_nonneg _))
      (Real.rpow_nonneg (finIdeleNorm_pos _).le _)) hM_C_pos.le
  have hsumm_on_C (z : UpperHalfPlane) (hzC : z ∈ C) :
      Summable (fun γ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K ↦
        ‖indefBergmanDiagTerm D τ₀ hsplit w φ q.out γ.out z‖) ∧
      (∑' γ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K,
        ‖indefBergmanDiagTerm D τ₀ hsplit w φ q.out γ.out z‖) ≤ M_q := by
    let e := indefProjGammaCosetEquiv D τ₀ K q.out
    have hrow (c : D.plusGroup τ₀ ⧸ D.indefCosetStab τ₀ K q.out) :
        Summable (fun δ : indefProjGamma' D τ₀ K q.out ↦
          ‖indefBergmanDiagTerm D τ₀ hsplit w φ q.out (e (c, δ)).out z‖) ∧
        (∑' δ : indefProjGamma' D τ₀ K q.out,
          ‖indefBergmanDiagTerm D τ₀ hsplit w φ q.out (e (c, δ)).out z‖) ≤
          if c ∈ hS_fin.toFinset then termBound c else 0 := by
      by_cases hc : c ∈ hS_fin.toFinset
      · have hφ_ne : φ (q.out⁻¹ * D.diagEmb c.out.1 * q.out) ≠ 0 := hS_fin.mem_toFinset.mp hc
        obtain ⟨hs_u, hbd_u⟩ := hM_C z hzC ((D.toGL2Real τ₀ hsplit c.out.1)⁻¹ • z)
        let K_c : ℝ := ‖φ (q.out⁻¹ * D.diagEmb c.out.1 * q.out)‖ * C_rep * c_k *
          (finIdeleNorm (D.adelicNrd (D.diagEmb c.out.1))) ^ (-(((k₀ : ℝ) - 2) / 2))
        have hs_c : Summable fun δ : indefProjGamma' D τ₀ K q.out ↦
            ‖indefBergmanDiagTerm D τ₀ hsplit w φ q.out (e (c, δ)).out z‖ := by
          refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun δ ↦ ?_) (hs_u.mul_left K_c)
          rw [hterm_eq_coset c δ z]
          have h1 := hcoset_bound c δ z
          rw [ite_eq_right hφ_ne] at h1
          simpa [K_c, mul_assoc] using h1
        refine ⟨hs_c, ?_⟩
        rw [ite_eq_left hc]
        have hK_nn : 0 ≤ K_c := by
          dsimp [K_c, C_rep, c_k]
          have hC_nn : 0 ≤ ∏ τ : I, ((w.k τ.1 : ℝ) - 1) :=
            Finset.prod_nonneg fun τ _ ↦ by linarith [show (2 : ℝ) ≤ w.k τ.1 from Nat.cast_le.mpr (hw τ.1)]
          exact mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) hC_nn) (norm_nonneg _))
            (Real.rpow_nonneg (finIdeleNorm_pos _).le _)
        calc ∑' δ, ‖indefBergmanDiagTerm D τ₀ hsplit w φ q.out (e (c, δ)).out z‖
            ≤ ∑' δ, K_c * (‖bergmanFactor1D (w.k τ₀) ((D.toGL2Real τ₀ hsplit c.out.1)⁻¹ • z) (δ • z)‖ *
                ((D.toGL2Real τ₀ hsplit c.out.1)⁻¹ • z).im ^ ((w.k τ₀ : ℝ) / 2) * (δ • z).im ^ ((w.k τ₀ : ℝ) / 2)) :=
              hs_c.tsum_le_tsum (fun δ ↦ by
                rw [hterm_eq_coset c δ z]
                have h1 := hcoset_bound c δ z
                rw [ite_eq_right hφ_ne] at h1
                simpa [K_c, mul_assoc] using h1) (hs_u.mul_left K_c)
          _ = K_c * ∑' δ, ‖bergmanFactor1D (w.k τ₀) ((D.toGL2Real τ₀ hsplit c.out.1)⁻¹ • z) (δ • z)‖ *
                ((D.toGL2Real τ₀ hsplit c.out.1)⁻¹ • z).im ^ ((w.k τ₀ : ℝ) / 2) * (δ • z).im ^ ((w.k τ₀ : ℝ) / 2) :=
              tsum_mul_left
          _ ≤ K_c * M_C := mul_le_mul_of_nonneg_left hbd_u hK_nn
          _ = termBound c := rfl
      · have hφ0 : φ (q.out⁻¹ * D.diagEmb c.out.1 * q.out) = 0 := by
          by_contra hne; exact hc (hS_fin.mem_toFinset.mpr hne)
        have hzero (δ : indefProjGamma' D τ₀ K q.out) :
            ‖indefBergmanDiagTerm D τ₀ hsplit w φ q.out (e (c, δ)).out z‖ = 0 := by
          rw [hterm_eq_coset c δ z]
          have h1 := hcoset_bound c δ z
          simp only [hφ0, ite_true] at h1
          exact le_antisymm h1 (norm_nonneg _)
        simp [hzero, hc]
    have hrow_sum : Summable fun c : D.plusGroup τ₀ ⧸ D.indefCosetStab τ₀ K q.out ↦
        ∑' δ : indefProjGamma' D τ₀ K q.out,
          ‖indefBergmanDiagTerm D τ₀ hsplit w φ q.out (e (c, δ)).out z‖ := by
      refine summable_of_ne_finset_zero (s := hS_fin.toFinset) fun c hc ↦ ?_
      have hbd := (hrow c).2
      rw [ite_eq_right hc] at hbd
      exact le_antisymm hbd (tsum_nonneg fun _ ↦ norm_nonneg _)
    have hsumm_prod : Summable fun p : (D.plusGroup τ₀ ⧸ D.indefCosetStab τ₀ K q.out) ×
        indefProjGamma' D τ₀ K q.out ↦ ‖indefBergmanDiagTerm D τ₀ hsplit w φ q.out (e p).out z‖ :=
      (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr ⟨fun c ↦ (hrow c).1, hrow_sum⟩
    have hsumm_γ : Summable fun γ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K ↦
        ‖indefBergmanDiagTerm D τ₀ hsplit w φ q.out γ.out z‖ :=
      e.summable_iff.mp hsumm_prod
    refine ⟨hsumm_γ, ?_⟩
    rw [← e.tsum_eq (fun γ ↦ ‖indefBergmanDiagTerm D τ₀ hsplit w φ q.out γ.out z‖),
      hsumm_prod.tsum_prod' (fun c ↦ (hrow c).1)]
    calc ∑' c : D.plusGroup τ₀ ⧸ D.indefCosetStab τ₀ K q.out,
          ∑' δ : indefProjGamma' D τ₀ K q.out,
            ‖indefBergmanDiagTerm D τ₀ hsplit w φ q.out (e (c, δ)).out z‖
        ≤ ∑' c : D.plusGroup τ₀ ⧸ D.indefCosetStab τ₀ K q.out,
            if c ∈ hS_fin.toFinset then termBound c else 0 :=
          hrow_sum.tsum_le_tsum (fun c ↦ (hrow c).2)
            (summable_of_ne_finset_zero (s := hS_fin.toFinset) fun _ hc ↦ ite_eq_right hc)
      _ = M_q := by
          rw [tsum_eq_sum (s := hS_fin.toFinset) (fun _ hc ↦ ite_eq_right hc)]
          exact Finset.sum_congr rfl fun c hc ↦ ite_eq_left hc
  refine ⟨M_q, hM_q_nn, fun z₀ ↦ ?_⟩
  let _ := indefProjGammaConjAction D τ₀ K q.out
  obtain ⟨δ₀, hδ₀_stab, hδ₀C⟩ := hC_cov z₀
  let δ_q : indefProjGamma' D τ₀ K q.out := QuotientGroup.mk ⟨δ₀, hδ₀_stab⟩
  let z := δ_q • z₀
  have hzC : z ∈ C := hδ₀C
  obtain ⟨hsC, hbdC⟩ := hsumm_on_C z hzC
  let σ : (D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K) ≃
      (D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K) := MulAction.toPerm δ_q
  have hterm_eq (γ : D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K) :
      ‖indefBergmanDiagTerm D τ₀ hsplit w φ q.out γ.out z₀‖ =
        ‖indefBergmanDiagTerm D τ₀ hsplit w φ q.out (σ γ).out z‖ := by
    change _ = ‖indefBergmanDiagTerm D τ₀ hsplit w φ q.out (δ_q • γ).out (δ_q • z₀)‖
    rw [indefBergmanDiagTerm_pGamma_smul D τ₀ hsplit w K hZ hφ q.out δ_q γ z₀]
  simp_rw [hterm_eq]
  exact ⟨hsC.comp_injective σ.injective, by
    rw [σ.tsum_eq (fun γ ↦ ‖indefBergmanDiagTerm D τ₀ hsplit w φ q.out γ.out z‖)]
    exact hbdC⟩

omit [Field F] [NumberField F] [IsTotallyReal F] in
lemma measurable_tsum_countable {ι : Type*} [Countable ι]
    (g : ι → UpperHalfPlane → ℂ) (hg_m : ∀ i, Measurable (g i))
    (hg_s : ∀ z, Summable fun i ↦ g i z) :
    Measurable (fun z ↦ ∑' i, g i z) := by
  obtain ⟨emb, hemb⟩ := Countable.exists_injective_nat ι
  let gN : ℕ → UpperHalfPlane → ℂ := fun n z ↦
    if h : ∃ i, emb i = n then g h.choose z else 0
  have hgN_m (n : ℕ) : Measurable (gN n) := by
    dsimp [gN]; split_ifs with h
    · exact hg_m h.choose
    · exact measurable_const
  have h1 (i : ι) (z : UpperHalfPlane) : gN (emb i) z = g i z := by
    dsimp [gN]; split_ifs with h
    · rw [hemb h.choose_spec]
    · exact absurd ⟨i, rfl⟩ h
  have h0 (z : UpperHalfPlane) : ∀ n ∉ Set.range emb, gN n z = 0 := fun n hn ↦ by
    dsimp [gN]; split_ifs with h
    · exact absurd ⟨h.choose, h.choose_spec⟩ hn
    · rfl
  have htsum_N (z : UpperHalfPlane) : ∑' i, g i z = ∑' n : ℕ, gN n z := by
    refine (tsum_eq_tsum_of_hasSum_iff_hasSum fun {a} ↦ ?_).symm
    have hs := (hemb.hasSum_iff (f := fun n ↦ gN n z) (a := a) (h0 z)).symm
    simpa only [Function.comp_def, h1] using hs
  have h_tend (z : UpperHalfPlane) :
      Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, gN n z) Filter.atTop
        (nhds (∑' i, g i z)) := by
    rw [htsum_N z]
    have hsN : Summable fun n : ℕ ↦ gN n z := by
      rw [← hemb.summable_iff (f := fun n ↦ gN n z) (h0 z)]
      simpa only [Function.comp_def, h1] using hg_s z
    exact hsN.hasSum.tendsto_sum_nat
  exact measurable_of_tendsto_metrizable (fun N ↦ Finset.measurable_sum _ fun n _ ↦ hgN_m n)
    (tendsto_pi_nhds.mpr h_tend)

omit [Field F] [NumberField F] [IsTotallyReal F] in
def orbitSigmaEquiv' {G α : Type*} [Group G] [MulAction G α] :
    (Σ o : MulAction.orbitRel.Quotient G α,
      {a : α // Quotient.mk (MulAction.orbitRel G α) a = o}) ≃ α where
  toFun p := p.2.1
  invFun a := ⟨Quotient.mk _ a, ⟨a, rfl⟩⟩
  left_inv := fun ⟨_, ⟨_, ha⟩⟩ ↦ by subst ha; rfl
  right_inv := fun _ ↦ rfl

omit [Field F] [NumberField F] [IsTotallyReal F] in
lemma integral_tsum_eq_tsum_orbits {G α : Type*} [Group G] [MulAction G α] [Countable α]
    (μ : Measure UpperHalfPlane) [IsFiniteMeasure μ]
    (f : α → UpperHalfPlane → ℂ)
    (hf_m : ∀ a, Measurable (f a))
    (M : ℝ) (hf_bd : ∀ z, Summable (fun a ↦ ‖f a z‖) ∧ ∑' a, ‖f a z‖ ≤ M) :
    ∫ z, (∑' a, f a z) ∂μ =
      ∑' o : MulAction.orbitRel.Quotient G α,
        ∫ z, (∑' a : {a : α // Quotient.mk (MulAction.orbitRel G α) a = o}, f a.1 z) ∂μ := by
  let e_orb := @orbitSigmaEquiv' G α _ inferInstance
  let F_orb (o : MulAction.orbitRel.Quotient G α) (z : UpperHalfPlane) : ℂ :=
    ∑' a : {a : α // Quotient.mk (MulAction.orbitRel G α) a = o}, f a.1 z
  have htsum_eq (z : UpperHalfPlane) : ∑' a : α, f a z = ∑' o, F_orb o z := by
    have hs_norm := (hf_bd z).1
    have hs_sigma : Summable fun p : Σ o : MulAction.orbitRel.Quotient G α,
        {a : α // Quotient.mk (MulAction.orbitRel G α) a = o} ↦ f (e_orb p) z :=
      e_orb.summable_iff.mpr hs_norm.of_norm
    rw [← e_orb.tsum_eq (fun a ↦ f a z)]
    exact hs_sigma.tsum_sigma' (fun o ↦ hs_sigma.sigma_factor o)
  have h_aesm (o : MulAction.orbitRel.Quotient G α) : AEStronglyMeasurable (F_orb o) μ :=
    (measurable_tsum_countable
      (fun a : {a : α // Quotient.mk (MulAction.orbitRel G α) a = o} ↦ fun z ↦ f a.1 z)
      (fun a ↦ hf_m a.1)
      (fun z ↦ ((hf_bd z).1.subtype _).of_norm)).aestronglyMeasurable
  have h_lt : (∑' o : MulAction.orbitRel.Quotient G α, ∫⁻ z, ‖F_orb o z‖ₑ ∂μ) ≠ ⊤ := by
    have h_enorm_le (o : MulAction.orbitRel.Quotient G α) (z : UpperHalfPlane) :
        ‖F_orb o z‖ₑ ≤ ∑' a : {a : α // Quotient.mk (MulAction.orbitRel G α) a = o}, ‖f a.1 z‖ₑ := by
      have hs_sub := (hf_bd z).1.subtype (fun a : α ↦ Quotient.mk (MulAction.orbitRel G α) a = o)
      have h1 : ‖F_orb o z‖ ≤ ∑' a : {a : α // Quotient.mk (MulAction.orbitRel G α) a = o}, ‖f a.1 z‖ :=
        norm_tsum_le_tsum_norm hs_sub
      calc ‖F_orb o z‖ₑ = ENNReal.ofReal ‖F_orb o z‖ := (ofReal_norm _).symm
        _ ≤ ENNReal.ofReal (∑' a : {a : α // Quotient.mk (MulAction.orbitRel G α) a = o}, ‖f a.1 z‖) :=
            ENNReal.ofReal_le_ofReal h1
        _ = ∑' a : {a : α // Quotient.mk (MulAction.orbitRel G α) a = o}, ‖f a.1 z‖ₑ := by
            rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hs_sub]
            simp only [ofReal_norm]
    have hmeas_row (o : MulAction.orbitRel.Quotient G α) :
        Measurable (fun z ↦ ∑' a : {a : α // Quotient.mk (MulAction.orbitRel G α) a = o}, ‖f a.1 z‖ₑ) :=
      Measurable.tsum fun a ↦ (hf_m a.1).eNorm
    have h_sum_le :
        (∑' o : MulAction.orbitRel.Quotient G α, ∫⁻ z, ‖F_orb o z‖ₑ ∂μ) ≤
          ENNReal.ofReal M * μ Set.univ := by
      calc (∑' o, ∫⁻ z, ‖F_orb o z‖ₑ ∂μ)
          ≤ ∑' o, ∫⁻ z, (∑' a : {a : α // Quotient.mk (MulAction.orbitRel G α) a = o},
              ‖f a.1 z‖ₑ) ∂μ := tsum_le_tsum fun o ↦ lintegral_mono fun z ↦ h_enorm_le o z
        _ = ∫⁻ z, (∑' o, ∑' a : {a : α // Quotient.mk (MulAction.orbitRel G α) a = o},
              ‖f a.1 z‖ₑ) ∂μ := (lintegral_tsum fun o ↦ (hmeas_row o).aemeasurable).symm
        _ = ∫⁻ z, (∑' a : α, ‖f a z‖ₑ) ∂μ := by
            refine lintegral_congr fun z ↦ ?_
            rw [← e_orb.tsum_eq, tsum_sigma']; rfl
        _ ≤ ∫⁻ _ : UpperHalfPlane, ENNReal.ofReal M ∂μ := by
            refine lintegral_mono fun z ↦ ?_
            have h2 := (hf_bd z).2
            calc (∑' a : α, ‖f a z‖ₑ)
                = ENNReal.ofReal (∑' a : α, ‖f a z‖) := by
                  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) (hf_bd z).1]
                  simp only [ofReal_norm]
              _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal h2
        _ = ENNReal.ofReal M * μ Set.univ := by rw [lintegral_const]
    exact (h_sum_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ Set.univ))).ne
  rw [integral_congr_ae (Filter.Eventually.of_forall htsum_eq)]
  exact integral_tsum h_aesm h_lt

lemma countable_plusGroup_quot (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (K : Subgroup D.QuatAdelic) :
    Countable (D.plusGroup τ₀ ⧸ D.indefCenterUnitsIn τ₀ K) := by
  have : Countable F := Function.Injective.countable (Module.Free.chooseBasis ℚ F).equivFun.injective
  have : Countable D.Carrier := Function.Injective.countable
    (fun x y h ↦ QuaternionAlgebra.ext (congrArg Prod.fst h) (congrArg (fun p ↦ p.2.1) h)
      (congrArg (fun p ↦ p.2.2.1) h) (congrArg (fun p ↦ p.2.2.2) h) :
      Function.Injective fun x : D.Carrier ↦ (x.re, x.imI, x.imJ, x.imK))
  have : Countable D.Carrierˣ := Function.Injective.countable Units.val_injective
  have : Countable (D.plusGroup τ₀) := Subtype.countable
  exact Function.Surjective.countable QuotientGroup.mk_surjective

end Lib.HilbertGalois.ITF
