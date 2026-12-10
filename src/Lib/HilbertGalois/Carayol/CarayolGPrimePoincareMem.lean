module

public import Lib.HilbertGalois.Carayol.CarayolGPrimeForms
public import Lib.HilbertGalois.Carayol.CarayolGPrimePoincareSeries

/-!
# Holomorphicity, Equivariance, and `IndefGPrimeForms` Membership of `gPrimePoincareSeries`

Proves `gPrimePoincareSeries_holomorphic`, `gPrimePoincareSeries_slash_equiv`, and
`gPrimePoincareSeries_mem_indefGPrimeForms`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Metric UpperHalfPlane NumberField Lib.HilbertModularForms
open scoped ComplexConjugate UpperHalfPlane MatrixGroups InnerProductSpace NNReal ENNReal

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section PoincareMemGPrime

theorem gPrimePoincareSeries_holomorphic (D : QuatAlg F) (τ₀ : InfinitePlace F)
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
    (c : G'CurveComponents D d K) (z : UpperHalfPlane) (v₀ : IndefWeightSpace F τ₀ w)
    (g : carayolSimilAdelic D d)
    (j : ∀ τ : {τ : InfinitePlace F // τ ≠ τ₀}, Fin (w.k τ.1 - 2 + 1)) :
    DifferentiableOn ℂ (fun u : ℂ ↦
      gPrimePoincareSeries D τ₀ hsplit w χ K c z v₀ (UpperHalfPlane.ofComplex u) g j)
      {u : ℂ | 0 < u.im} := by
  by_cases hwit : ∃ γ₀ : carayolSimilRatPos D d, c.out⁻¹ * carayolSimilRatPosToAdelic γ₀ * g ∈ K
  · rcases hwit with ⟨γ₀, hγ₀⟩
    intro u₀ hu₀
    have hu₀_im : 0 < u₀.im := hu₀
    let U : Set ℂ := Metric.ball u₀ (u₀.im / 4)
    have hU_sub : U ⊆ {u : ℂ | 0 < u.im} := fun u hu ↦ by
      have him : |u.im - u₀.im| ≤ dist u u₀ :=
        (Complex.abs_im_le_norm (u - u₀)).trans_eq (dist_eq_norm u u₀).symm
      change 0 < u.im; linarith [neg_abs_le (u.im - u₀.im), Metric.mem_ball.mp hu]
    obtain ⟨ub, hub_sum, hub_bd⟩ := gPrimePoincareSeries_locallyUniform_bound D τ₀ hF hindef hsplit
      𝒪 hk₀ hw_ge hw_par χ hχ_cen hNeat c z v₀ γ₀ hγ₀ j hu₀_im
    have htsum_diff : DifferentiableOn ℂ (fun u : ℂ ↦ ∑' η : gPrimeGammaStab D d K c.out,
        gPrimePoincareSlashRep D τ₀ hsplit w χ (η.1 * γ₀) z (UpperHalfPlane.ofComplex u) v₀ j) U :=
      Complex.differentiableOn_tsum_of_summable_norm hub_sum
        (fun η ↦ (gPrimePoincareSlashRep_differentiableOn D τ₀ hsplit w χ _ z v₀ j).mono hU_sub)
        Metric.isOpen_ball hub_bd
    have hcongr : Set.EqOn
        (fun u : ℂ ↦ gPrimePoincareSeries D τ₀ hsplit w χ K c z v₀ (UpperHalfPlane.ofComplex u) g j)
        (fun u : ℂ ↦ ∑' η : gPrimeGammaStab D d K c.out,
          gPrimePoincareSlashRep D τ₀ hsplit w χ (η.1 * γ₀) z (UpperHalfPlane.ofComplex u) v₀ j)
        U := fun u _ ↦ by
      have heq := gPrimePoincareSeries_eq_tsum_gammaStab D τ₀ hsplit w χ K c z
        (UpperHalfPlane.ofComplex u) v₀ hγ₀
      have hsum_u := gPrimePoincareSeries_summable_gammaStab D τ₀ hF hindef hsplit 𝒪 hk₀
        hw_ge hw_par χ hχ_cen hNeat c z (UpperHalfPlane.ofComplex u) v₀ hγ₀
      exact (congrFun heq j).trans ((Pi.hasSum.mp hsum_u.hasSum j).tsum_eq.symm)
    exact ((htsum_diff.congr hcongr).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (div_pos hu₀_im (by norm_num))))).differentiableWithinAt
  · refine (differentiableOn_const (0 : ℂ)).congr fun u _ ↦ ?_
    have h0 : gPrimePoincareSeries D τ₀ hsplit w χ K c z v₀ (UpperHalfPlane.ofComplex u) g = 0 := by
      rw [gPrimePoincareSeries]
      refine (tsum_congr fun γ ↦ ?_).trans tsum_zero
      simp [show ¬ (c.out⁻¹ * carayolSimilRatPosToAdelic γ * g ∈ K) from fun h ↦ hwit ⟨γ, h⟩]
    simp [h0]

open Classical in
lemma gPrimePoincareSeries_slash_equiv (D : QuatAlg F) (τ₀ : InfinitePlace F)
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
    (c : G'CurveComponents D d K) (z : UpperHalfPlane) (v₀ : IndefWeightSpace F τ₀ w)
    (η : carayolSimilRatPos D d) (d_η : D.plusGroup τ₀) (e_η : (cmCompositum F d)ˣ)
    (hη : η.1.val = e_η • quatMap (algebraMap F (cmCompositum F d)) d_η.1.val)
    (g : carayolSimilAdelic D d) (y : UpperHalfPlane) :
    indefSlash D τ₀ hsplit w d_η.1
        (fun u ↦ gPrimePoincareSeries D τ₀ hsplit w χ K c z v₀ u (carayolSimilRatPosToAdelic η * g)) y =
      (χ (New.principalIdele e_η) : ℂ) • D.indefWeightRep τ₀ w d_η.1
        (gPrimePoincareSeries D τ₀ hsplit w χ K c z v₀ y g) := by
  let s_η : ℂ := (realEmb τ₀ (D.nrd d_η.1.val) : ℂ) ^ (1 - w.detPow τ₀) *
    (UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit d_η.1) y) ^ (-(w.k τ₀ : ℤ))
  have hsum1 := gPrimePoincareSeries_summable D τ₀ hF hindef hsplit 𝒪 hk₀ hw_ge hw_par
    χ hχ_cen hNeat c z (D.toGL2Real τ₀ hsplit d_η.1 • y) v₀ (carayolSimilRatPosToAdelic η * g)
  have hsum2 := gPrimePoincareSeries_summable D τ₀ hF hindef hsplit 𝒪 hk₀ hw_ge hw_par
    χ hχ_cen hNeat c z y v₀ g
  have hmem (γ : carayolSimilRatPos D d) :
      (c.out⁻¹ * carayolSimilRatPosToAdelic γ * (carayolSimilRatPosToAdelic η * g) ∈ K) ↔
        (c.out⁻¹ * carayolSimilRatPosToAdelic (γ * η) * g ∈ K) := by
    simp only [map_mul, mul_assoc]
  let R : IndefWeightSpace F τ₀ w →L[ℂ] IndefWeightSpace F τ₀ w :=
    (D.indefWeightRep τ₀ w d_η.1).toContinuousLinearMap
  have hterm (γ : carayolSimilRatPos D d) :
      s_η • gPrimePoincareSlashRep D τ₀ hsplit w χ γ z (D.toGL2Real τ₀ hsplit d_η.1 • y) v₀ =
        (χ (New.principalIdele e_η) : ℂ) • R (gPrimePoincareSlashRep D τ₀ hsplit w χ (γ * η) z y v₀) :=
    gPrimePoincareSlashRep_slash_left D τ₀ hsplit hw_ge hw_par χ hχ_cen γ η d_η e_η hη z y v₀
  have htsum_eq : (∑' γ : carayolSimilRatPos D d, s_η •
        if c.out⁻¹ * carayolSimilRatPosToAdelic γ * (carayolSimilRatPosToAdelic η * g) ∈ K then
          gPrimePoincareSlashRep D τ₀ hsplit w χ γ z (D.toGL2Real τ₀ hsplit d_η.1 • y) v₀
        else 0) =
      ∑' γ : carayolSimilRatPos D d, (χ (New.principalIdele e_η) : ℂ) •
        R (if c.out⁻¹ * carayolSimilRatPosToAdelic (γ * η) * g ∈ K then
          gPrimePoincareSlashRep D τ₀ hsplit w χ (γ * η) z y v₀ else 0) := by
    refine tsum_congr fun γ ↦ ?_
    rw [hmem γ]; split_ifs
    · exact hterm γ
    · simp only [smul_zero, map_zero]
  have hsum2' : Summable fun γ : carayolSimilRatPos D d ↦
      if c.out⁻¹ * carayolSimilRatPosToAdelic (γ * η) * g ∈ K then
        gPrimePoincareSlashRep D τ₀ hsplit w χ (γ * η) z y v₀
      else 0 := (Equiv.mulRight η).summable_iff.mpr hsum2
  have hR_sum : (∑' γ : carayolSimilRatPos D d, R
      (if c.out⁻¹ * carayolSimilRatPosToAdelic (γ * η) * g ∈ K then
        gPrimePoincareSlashRep D τ₀ hsplit w χ (γ * η) z y v₀ else 0)) =
      R (∑' γ : carayolSimilRatPos D d,
        if c.out⁻¹ * carayolSimilRatPosToAdelic (γ * η) * g ∈ K then
          gPrimePoincareSlashRep D τ₀ hsplit w χ (γ * η) z y v₀ else 0) :=
    (R.map_tsum hsum2').symm
  have hR_smul : (∑' γ : carayolSimilRatPos D d, (χ (New.principalIdele e_η) : ℂ) •
      R (if c.out⁻¹ * carayolSimilRatPosToAdelic (γ * η) * g ∈ K then
        gPrimePoincareSlashRep D τ₀ hsplit w χ (γ * η) z y v₀ else 0)) =
      (χ (New.principalIdele e_η) : ℂ) • (∑' γ : carayolSimilRatPos D d, R
        (if c.out⁻¹ * carayolSimilRatPosToAdelic (γ * η) * g ∈ K then
          gPrimePoincareSlashRep D τ₀ hsplit w χ (γ * η) z y v₀ else 0)) :=
    ((hsum2'.map R R.continuous).hasSum.const_smul (χ (New.principalIdele e_η) : ℂ)).tsum_eq
  have h_series : (∑' γ : carayolSimilRatPos D d,
      if c.out⁻¹ * carayolSimilRatPosToAdelic (γ * η) * g ∈ K then
        gPrimePoincareSlashRep D τ₀ hsplit w χ (γ * η) z y v₀ else 0) =
      gPrimePoincareSeries D τ₀ hsplit w χ K c z v₀ y g := by
    rw [gPrimePoincareSeries]
    exact (Equiv.mulRight η).tsum_eq
      (fun γ ↦ if c.out⁻¹ * carayolSimilRatPosToAdelic γ * g ∈ K then
        gPrimePoincareSlashRep D τ₀ hsplit w χ γ z y v₀ else 0)
  have h_lhs : indefSlash D τ₀ hsplit w d_η.1
      (fun u ↦ gPrimePoincareSeries D τ₀ hsplit w χ K c z v₀ u (carayolSimilRatPosToAdelic η * g)) y =
      s_η • ∑' γ : carayolSimilRatPos D d,
        if c.out⁻¹ * carayolSimilRatPosToAdelic γ * (carayolSimilRatPosToAdelic η * g) ∈ K then
          gPrimePoincareSlashRep D τ₀ hsplit w χ γ z (D.toGL2Real τ₀ hsplit d_η.1 • y) v₀
        else 0 := rfl
  rw [h_lhs, ← (hsum1.hasSum.const_smul s_η).tsum_eq, htsum_eq, hR_smul, hR_sum, h_series]
  rfl

/-- `P_{z, c, v₀}` lies in `IndefGPrimeForms D τ₀ hsplit d w χ K`. -/
theorem gPrimePoincareSeries_mem_indefGPrimeForms (D : QuatAlg F) (τ₀ : InfinitePlace F)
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
    (c : G'CurveComponents D d K) (z : UpperHalfPlane) (v₀ : IndefWeightSpace F τ₀ w) :
    gPrimePoincareSeries D τ₀ hsplit w χ K c z v₀ ∈ IndefGPrimeForms D τ₀ hsplit d w χ K :=
  ⟨fun η d_η e_η hη g y ↦ gPrimePoincareSeries_slash_equiv D τ₀ hF hindef hsplit 𝒪 hk₀ hw_ge hw_par
     χ hχ_cen hNeat c z v₀ η d_η e_η hη g y,
   fun _ hu y g ↦ gPrimePoincareSeries_right_inv D τ₀ hsplit w χ K c z v₀ hu y g,
   fun g j ↦ gPrimePoincareSeries_holomorphic D τ₀ hF hindef hsplit 𝒪 hk₀ hw_ge hw_par
     χ hχ_cen hNeat c z v₀ g j⟩

end PoincareMemGPrime

end Lib.HilbertGalois.Carayol
