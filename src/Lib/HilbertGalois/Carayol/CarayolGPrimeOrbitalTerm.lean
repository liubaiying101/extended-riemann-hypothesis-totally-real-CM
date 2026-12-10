module

public import Lib.HilbertGalois.Carayol.CarayolGPrimeKernel
import Lib.HilbertGalois.Carayol.CarayolHyperbolicField
import Lib.HilbertGalois.Carayol.CarayolSimilFrameShift
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.RingTheory.Coalgebra.CoassocSimps
import Mathlib.RingTheory.TotallySplit

/-!
# Native `G'` Orbital Terms and Diagonal Kernel Trace Identity

1. `gPrimeOrbitalTerm`, `gPrimeOrbitalTerm_eq`, `continuous_gPrimeOrbitalTerm`,
   and `gPrimeOrbitalTerm_conj`.
2. `gPrimePoincareKernel_diag_trace_eq`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Metric UpperHalfPlane NumberField Lib.HilbertModularForms
open scoped ComplexConjugate UpperHalfPlane MatrixGroups InnerProductSpace NNReal ENNReal Pointwise

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section GPrimeOrbitalTerm

open Classical in
/-- Native `G'` orbital trace term `tr(gPrimePoincareSlashRep γ z z) * y(z)^{k₀}`. -/
def gPrimeOrbitalTerm (D : QuatAlg F) (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀)
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] (w : QuatWeight F)
    (χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ) (γ : carayolSimilRatPos D d)
    (z : UpperHalfPlane) : ℂ :=
  LinearMap.trace ℂ (IndefWeightSpace F τ₀ w)
    (gPrimePoincareSlashRep D τ₀ hsplit w χ γ z z) * (z.im : ℂ) ^ (w.k τ₀)

lemma gPrimeOrbitalTerm_eq (D : QuatAlg F) (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀)
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] {w : QuatWeight F} {c_w : ℤ}
    (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ)
    (hχ_cen : ∀ u : Fˣ,
      (χ (New.principalIdele (Units.map (algebraMap F (cmCompositum F d)).toMonoidHom u)) : ℂ) =
        centralSign c_w u)
    {γ : carayolSimilRatPos D d} (d₀ : D.plusGroup τ₀) (e_γ : (cmCompositum F d)ˣ)
    (hγ : γ.1.val = e_γ.val • quatMap (algebraMap F (cmCompositum F d)) d₀.1.val)
    (z : UpperHalfPlane) :
    let M := D.toGL2Real τ₀ hsplit d₀.1
    gPrimeOrbitalTerm D τ₀ hsplit w χ γ z =
      (χ (New.principalIdele e_γ) : ℂ)⁻¹ *
        ((Real.sqrt M.det.val : ℂ) ^ (2 - c_w) *
          LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (D.indefWeightRep τ₀ w d₀.1⁻¹)) *
        orbitalIntegrand (w.k τ₀) M z := by
  intro M
  let d_det : ℝ := realEmb τ₀ (D.nrd d₀.1.val)
  have hd_pos : 0 < d_det := d₀.2
  have hM_det : M.det.val = d_det := (toGL2Real_trace_and_det D τ₀ hsplit d₀.1).2
  have hd_sqrt : (d_det : ℂ) = (Real.sqrt M.det.val : ℂ) ^ 2 := by
    rw [hM_det, ← Complex.ofReal_pow, Real.sq_sqrt hd_pos.le]
  have hd_pow : (d_det : ℂ) ^ (1 - w.detPow τ₀) =
      (Real.sqrt M.det.val : ℂ) ^ (2 - c_w) * (Real.sqrt M.det.val : ℂ) ^ (w.k τ₀) := by
    have hsr0 : (Real.sqrt M.det.val : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hM_det ▸ hd_pos))
    rw [hd_sqrt, ← zpow_natCast _ 2, ← _root_.zpow_mul, ← zpow_natCast _ (w.k τ₀),
      ← zpow_add₀ hsr0]
    congr 1; rw [show ((2 : ℕ) : ℤ) = 2 from rfl]; linarith [hw_par τ₀]
  have hrep : gPrimePoincareSlashRep D τ₀ hsplit w χ γ z z =
      ((χ (New.principalIdele e_γ) : ℂ)⁻¹ *
        (carayolBergman1D (w.k τ₀) (M • z) z * (d_det : ℂ) ^ (1 - w.detPow τ₀) *
          (UpperHalfPlane.denom M z) ^ (-(w.k τ₀ : ℤ)))) • D.indefWeightRep τ₀ w d₀.1⁻¹ := by
    rw [gPrimePoincareSlashRep_eq D τ₀ hsplit hw_ge hw_par χ hχ_cen d₀ e_γ hγ z z]
    ext v₀; simp only [poincareSlashRep, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.id_coe, id_eq, smul_smul]; rfl
  rw [gPrimeOrbitalTerm, hrep, map_smul, smul_eq_mul, hd_pow, orbitalIntegrand]
  ring

lemma continuous_gPrimeOrbitalTerm (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {w : QuatWeight F} {c_w : ℤ}
    (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ)
    (hχ_cen : ∀ u : Fˣ,
      (χ (New.principalIdele (Units.map (algebraMap F (cmCompositum F d)).toMonoidHom u)) : ℂ) =
        centralSign c_w u)
    (γ : carayolSimilRatPos D d) :
    Continuous (gPrimeOrbitalTerm D τ₀ hsplit w χ γ) := by
  obtain ⟨d₀, e_γ, hd₀, hγ⟩ := carayolSimilRatPos_hilbert90 (τ₀ := τ₀) γ.2
  have heq := funext fun z ↦ gPrimeOrbitalTerm_eq D τ₀ hsplit hw_ge hw_par χ hχ_cen
    ⟨d₀, hd₀⟩ e_γ hγ z
  rw [heq]
  simp_rw [orbitalIntegrand]
  refine continuous_const.mul (Continuous.mul (Continuous.mul (Continuous.mul ?_ continuous_const) ?_) ?_)
  · exact continuous_const.mul (Continuous.pow (continuous_const.div
      ((UpperHalfPlane.continuous_coe.comp (continuous_const_smul _)).sub
        (Complex.continuous_conj.comp UpperHalfPlane.continuous_coe))
      fun z ↦ sub_conj_ne_zero _ z) _)
  · exact Continuous.zpow₀
      (Continuous.add (continuous_const.mul UpperHalfPlane.continuous_coe) continuous_const) _
      fun z ↦ Or.inl (UpperHalfPlane.denom_ne_zero _ z)
  · exact (Complex.continuous_ofReal.comp UpperHalfPlane.continuous_im).pow _

lemma gPrimeOrbitalTerm_conj (D : QuatAlg F) (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀)
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] {w : QuatWeight F} {c_w : ℤ}
    (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ)
    (hχ_cen : ∀ u : Fˣ,
      (χ (New.principalIdele (Units.map (algebraMap F (cmCompositum F d)).toMonoidHom u)) : ℂ) =
        centralSign c_w u)
    (η : D.plusGroup τ₀) (η_G : carayolSimilRatPos D d)
    (hη_eq : η_G.1.val = quatMap (algebraMap F (cmCompositum F d)) η.1.val)
    (γ : carayolSimilRatPos D d) (z : UpperHalfPlane) :
    gPrimeOrbitalTerm D τ₀ hsplit w χ (η_G * γ * η_G⁻¹) (D.toGL2Real τ₀ hsplit η.1 • z) =
      gPrimeOrbitalTerm D τ₀ hsplit w χ γ z := by
  obtain ⟨d₀, e₀, hd₀, hγ⟩ := carayolSimilRatPos_hilbert90 (τ₀ := τ₀) γ.2
  let d_conj : D.plusGroup τ₀ := η * ⟨d₀, hd₀⟩ * η⁻¹
  have hconj_eq : (η_G * γ * η_G⁻¹).1.val =
      e₀.val • quatMap (algebraMap F (cmCompositum F d)) d_conj.1.val := by
    have hη_inv : η_G⁻¹.1.val = quatMap (algebraMap F (cmCompositum F d)) η⁻¹.1.val := by
      have hη1 : η_G.1.val * quatMap (algebraMap F (cmCompositum F d)) η⁻¹.1.val = 1 := by
        rw [hη_eq, ← map_mul, ← Units.val_mul, Subgroup.coe_inv, mul_inv_cancel, Units.val_one, map_one]
      calc η_G⁻¹.1.val = η_G⁻¹.1.val * 1 := (mul_one _).symm
        _ = η_G⁻¹.1.val * (η_G.1.val * quatMap (algebraMap F (cmCompositum F d)) η⁻¹.1.val) := by rw [hη1]
        _ = (η_G⁻¹.1.val * η_G.1.val) * quatMap (algebraMap F (cmCompositum F d)) η⁻¹.1.val := (mul_assoc _ _ _).symm
        _ = quatMap (algebraMap F (cmCompositum F d)) η⁻¹.1.val := by
            rw [show η_G⁻¹.1 = η_G.1⁻¹ from rfl, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    change η_G.1.val * γ.1.val * η_G⁻¹.1.val = _
    rw [hη_eq, hγ, hη_inv, mul_smul_comm, smul_mul_assoc, ← map_mul, ← map_mul]; rfl
  rw [gPrimeOrbitalTerm_eq D τ₀ hsplit hw_ge hw_par χ hχ_cen d_conj e₀ hconj_eq,
    gPrimeOrbitalTerm_eq D τ₀ hsplit hw_ge hw_par χ hχ_cen ⟨d₀, hd₀⟩ e₀ hγ]
  have hM : D.toGL2Real τ₀ hsplit d_conj.1 =
      D.toGL2Real τ₀ hsplit η.1 * D.toGL2Real τ₀ hsplit d₀ * (D.toGL2Real τ₀ hsplit η.1)⁻¹ := by
    simp [d_conj, map_mul, map_inv]
  have hdet : (D.toGL2Real τ₀ hsplit d_conj.1).det.val = (D.toGL2Real τ₀ hsplit d₀).det.val := by
    rw [hM]; simp only [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
    have hne : ((D.toGL2Real τ₀ hsplit η.1).det : ℝ) ≠ 0 := Units.ne_zero _
    field_simp [hne]
  have htr : LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (D.indefWeightRep τ₀ w d_conj.1⁻¹) =
      LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (D.indefWeightRep τ₀ w d₀⁻¹) := by
    have hinv : d_conj.1⁻¹ = (η.1 * d₀⁻¹) * η.1⁻¹ := by
      simp only [d_conj, Subgroup.coe_inv, Subgroup.coe_mul]; group
    rw [hinv, map_mul, LinearMap.trace_mul_comm, ← map_mul,
      show η.1⁻¹ * (η.1 * d₀⁻¹) = d₀⁻¹ by group]
  have hη_pos : 0 < (D.toGL2Real τ₀ hsplit η.1).det.val := by
    rw [(toGL2Real_trace_and_det D τ₀ hsplit η.1).2]; exact η.2
  have hd₀_pos : 0 < (D.toGL2Real τ₀ hsplit d₀).det.val := by
    rw [(toGL2Real_trace_and_det D τ₀ hsplit d₀).2]; exact hd₀
  rw [hdet, htr, hM, orbitalIntegrand_conj hη_pos hd₀_pos (w.k τ₀) z]

open Classical in
lemma gPrimePoincareKernel_diag_trace_eq (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {w : QuatWeight F} {c_w : ℤ}
    (hk₀ : 3 ≤ w.k τ₀) (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ)
    (hχ_cen : ∀ u : Fˣ,
      (χ (New.principalIdele (Units.map (algebraMap F (cmCompositum F d)).toMonoidHom u)) : ℂ) =
        centralSign c_w u)
    {K : Subgroup (carayolSimilAdelic D d)} (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K)
    {ι : Type*} (I : Finset ι) (a : ι → ℂ) (h : ι → carayolSimilAdelic D d)
    (c : G'CurveComponents D d K) (z : UpperHalfPlane) :
    LinearMap.trace ℂ (IndefWeightSpace F τ₀ w)
        (gPrimePoincareKernel D τ₀ hF hindef hsplit 𝒪 hk₀ hw_ge hw_par χ hχ_cen hNeat
          I a h z z c.out c) *
      (z.im : ℂ) ^ (w.k τ₀) =
      ∑' γ : carayolSimilRatPos D d,
        gPrimeHeckeWeight D K I a h (c.out⁻¹ * carayolSimilRatPosToAdelic γ * c.out) *
          gPrimeOrbitalTerm D τ₀ hsplit w χ γ z := by
  let e := indefWeightUnitaryEquiv D τ₀ hindef w
  let ι₀ := ∀ τ : {τ : InfinitePlace F // τ ≠ τ₀}, Fin (w.k τ.1 - 2 + 1)
  let b (α : ι₀) : IndefWeightSpace F τ₀ w := e.symm (EuclideanSpace.basisFun ι₀ ℂ α)
  let T (γ : carayolSimilRatPos D d) := gPrimePoincareSlashRep D τ₀ hsplit w χ γ z z
  have htr_lin (A : IndefWeightSpace F τ₀ w →ₗ[ℂ] IndefWeightSpace F τ₀ w) :
      LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) A =
        ∑ α : ι₀, ⟪EuclideanSpace.basisFun ι₀ ℂ α, e (A (b α))⟫_ℂ := by
    have hconj : LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) A =
        LinearMap.trace ℂ (EuclideanSpace ℂ ι₀) ((e.toLinearMap.comp A).comp e.symm.toLinearMap) := by
      conv_lhs => rw [show A = e.symm.toLinearMap.comp (e.toLinearMap.comp A) from by ext v; simp]
      rw [LinearMap.trace_comp_comm']
    rw [hconj, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun ι₀ ℂ)]; rfl
  let L_coord (α : ι₀) : IndefWeightSpace F τ₀ w →L[ℂ] ℂ :=
    { toFun := fun v ↦ ⟪EuclideanSpace.basisFun ι₀ ℂ α, e v⟫_ℂ
      map_add' := fun _ _ ↦ by rw [map_add, inner_add_right]
      map_smul' := fun r v ↦ by rw [RingHom.id_apply, e.map_smul, inner_smul_right, smul_eq_mul]
      cont := Continuous.inner continuous_const e.continuous }
  have hs_α (α : ι₀) (i : ι) : Summable fun γ : carayolSimilRatPos D d ↦
      if c.out⁻¹ * carayolSimilRatPosToAdelic γ * (c.out * h i) ∈ K then L_coord α (T γ (b α)) else 0 :=
    ((gPrimePoincareSeries_summable D τ₀ hF hindef hsplit 𝒪 hk₀ hw_ge hw_par χ hχ_cen hNeat
      c z z (b α) (c.out * h i)).map (L_coord α) (L_coord α).continuous).congr fun γ ↦ by
        by_cases hmem : c.out⁻¹ * carayolSimilRatPosToAdelic γ * (c.out * h i) ∈ K <;>
          simp [hmem, L_coord, T]
  have hcoord (α : ι₀) (i : ι) :
      L_coord α (gPrimePoincareSeries D τ₀ hsplit w χ K c z (b α) z (c.out * h i)) =
        ∑' γ : carayolSimilRatPos D d,
          if c.out⁻¹ * carayolSimilRatPosToAdelic γ * (c.out * h i) ∈ K then
            L_coord α (T γ (b α))
          else 0 := by
    rw [gPrimePoincareSeries, (L_coord α).map_tsum (gPrimePoincareSeries_summable D τ₀ hF hindef hsplit
      𝒪 hk₀ hw_ge hw_par χ hχ_cen hNeat c z z (b α) (c.out * h i))]
    refine tsum_congr fun γ ↦ ?_; split_ifs <;> simp [T]
  have hsum_i (i : ι) : Summable fun γ : carayolSimilRatPos D d ↦
      if c.out⁻¹ * carayolSimilRatPosToAdelic γ * (c.out * h i) ∈ K then
        (a i * (z.im : ℂ) ^ (w.k τ₀)) * LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (T γ)
      else 0 := by
    refine ((summable_sum (s := Finset.univ) fun α _ ↦ hs_α α i).const_smul
      (a i * (z.im : ℂ) ^ (w.k τ₀))).congr fun γ ↦ ?_
    simp only [smul_eq_mul]; split_ifs
    · rw [htr_lin]; rfl
    · simp
  have hLHS : LinearMap.trace ℂ (IndefWeightSpace F τ₀ w)
        (gPrimePoincareKernel D τ₀ hF hindef hsplit 𝒪 hk₀ hw_ge hw_par χ hχ_cen hNeat
          I a h z z c.out c) * (z.im : ℂ) ^ (w.k τ₀) =
      ∑ i ∈ I, ∑' γ : carayolSimilRatPos D d,
        if c.out⁻¹ * carayolSimilRatPosToAdelic γ * (c.out * h i) ∈ K then
          (a i * (z.im : ℂ) ^ (w.k τ₀)) * LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (T γ) else 0 := by
    rw [gPrimePoincareKernel, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    have hsum_α : LinearMap.trace ℂ (IndefWeightSpace F τ₀ w)
          (gPrimePoincareKernelRight D τ₀ hF hindef hsplit 𝒪 hk₀ hw_ge hw_par χ hχ_cen hNeat
            (h i) z z c.out c) =
        ∑' γ : carayolSimilRatPos D d, ∑ α : ι₀,
          if c.out⁻¹ * carayolSimilRatPosToAdelic γ * (c.out * h i) ∈ K then
            L_coord α (T γ (b α)) else 0 := by
      calc LinearMap.trace ℂ (IndefWeightSpace F τ₀ w)
            (gPrimePoincareKernelRight D τ₀ hF hindef hsplit 𝒪 hk₀ hw_ge hw_par χ hχ_cen hNeat
              (h i) z z c.out c)
          = ∑ α : ι₀, ∑' γ : carayolSimilRatPos D d,
              if c.out⁻¹ * carayolSimilRatPosToAdelic γ * (c.out * h i) ∈ K then
                L_coord α (T γ (b α)) else 0 := by
              rw [htr_lin]; refine Finset.sum_congr rfl fun α _ ↦ ?_
              change L_coord α (gPrimePoincareSeries D τ₀ hsplit w χ K c z (b α) z (c.out * h i)) = _
              exact hcoord α i
        _ = ∑' γ : carayolSimilRatPos D d, ∑ α : ι₀,
              if c.out⁻¹ * carayolSimilRatPosToAdelic γ * (c.out * h i) ∈ K then
                L_coord α (T γ (b α)) else 0 :=
              (Summable.tsum_finsetSum (s := Finset.univ) fun α _ ↦ hs_α α i).symm
    rw [hsum_α, mul_assoc, mul_comm _ ((z.im : ℂ) ^ (w.k τ₀)), ← mul_assoc, ← tsum_mul_left]
    refine tsum_congr fun γ ↦ ?_
    rw [Finset.mul_sum]
    split_ifs with hmem
    · simp only [htr_lin, Finset.mul_sum]; rfl
    · simp
  rw [hLHS]
  trans ∑' γ : carayolSimilRatPos D d, ∑ i ∈ I,
      if c.out⁻¹ * carayolSimilRatPosToAdelic γ * (c.out * h i) ∈ K then
        (a i * (z.im : ℂ) ^ (w.k τ₀)) * LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (T γ) else 0
  · exact (Summable.tsum_finsetSum (s := I) fun i _ ↦ hsum_i i).symm
  · refine tsum_congr fun γ ↦ ?_
    simp only [gPrimeHeckeWeight, gPrimeOrbitalTerm, Finset.sum_mul, mul_assoc]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring

end GPrimeOrbitalTerm

end Lib.HilbertGalois.Carayol
