module

public import Lib.Shimura.GoodReduction.TorsionSizes

/-!
# Reduction of `HasMultiplicativeNorm` to a dominant degree family

Reduces `New.ThetaTori.HasMultiplicativeNorm v L` to shift bounds in the single dominant degree
family `(a • B₀, χ₀ ^ a)` for an ample datum `IsAmpleType B₀ χ₀`.
-/

@[expose] public section

noncomputable section

namespace New.ThetaTori

open Filter NNReal LatticeForm

/-- To show `HasMultiplicativeNorm v L`, it suffices that for a single ample datum `(B₀, χ₀)`,
the unit-constant shift bound holds for `(a • B₀, χ₀ ^ a)` at frequently many nonzero degrees
`a : ℕ`. -/
theorem hasMultiplicativeNorm_of_frequently_hasShiftBound
    {V : Type} [FinComplexSpace V] {L : Submodule ℤ V} [IsFullRankLattice L]
    {v : Valuation ℂ ℝ≥0} {B₀ : LatticeForm L} {χ₀ : V → ℂ}
    (h_ample : IsAmpleType B₀ χ₀)
    (h_freq : ∃ᶠ a : ℕ in atTop, a ≠ 0 ∧ ∀ w : torsionPoints L,
      ∀ f ∈ (a • B₀).thetaSpace (χ₀ ^ a), ∀ y : torsionPoints L,
      (a • B₀).sizeAt v f y ^ 2 ≤
        ⨆ x : torsionPoints L, (a • B₀).sizeAt v f x * (a • B₀).sizeAt v f (x + w)) :
    HasMultiplicativeNorm v L := by
  intro B C φ ψ hφ hψ
  refine le_antisymm ?_ ?_
  · exact ciSup_le' fun x ↦ mul_le_mul' (le_iSup_of_mem_sizes hφ x) (le_iSup_of_mem_sizes hψ x)
  · have h_pt : ∀ x y : torsionPoints L, φ x * ψ y ≤ iSup (φ * ψ) := by
      intro x y
      obtain ⟨a, ha_pos_reim, ha0, ha_shift⟩ :=
        ((h_ample.eventually_isPosRiemann_smul_sub (B + C)).and_frequently h_freq).exists
      have h_shift : (B + C).HasShiftBound v (y - x - 0) 1 :=
        HasShiftBound.of_isPosRiemann_sub (h_ample.nsmul ha0) ha_pos_reim.2 fun f hf z ↦ by
          simpa only [one_mul] using ha_shift (y - x - 0) f hf z
      simpa only [add_zero, ← Pi.mul_apply] using mul_le_iSup_of_hasShiftBound hφ hψ h_shift
    calc
      iSup φ * iSup ψ = ⨆ x, φ x * iSup ψ := NNReal.iSup_mul φ (iSup ψ)
      _ ≤ iSup (φ * ψ) := ciSup_le' fun x ↦ by
        rw [NNReal.mul_iSup]
        exact ciSup_le' fun y ↦ h_pt x y

/-- To show `HasMultiplicativeNorm v L`, it suffices that for a single ample datum `(B₀, χ₀)`,
the unit-constant shift bound holds for `(a • B₀, χ₀ ^ a)` for all sufficiently large `a : ℕ`. -/
theorem hasMultiplicativeNorm_of_eventually_hasShiftBound
    {V : Type} [FinComplexSpace V] {L : Submodule ℤ V} [IsFullRankLattice L]
    {v : Valuation ℂ ℝ≥0} {B₀ : LatticeForm L} {χ₀ : V → ℂ}
    (h_ample : IsAmpleType B₀ χ₀)
    (h_ev : ∀ᶠ a : ℕ in atTop, ∀ w : torsionPoints L,
      ∀ f ∈ (a • B₀).thetaSpace (χ₀ ^ a), ∀ y : torsionPoints L,
      (a • B₀).sizeAt v f y ^ 2 ≤
        ⨆ x : torsionPoints L, (a • B₀).sizeAt v f x * (a • B₀).sizeAt v f (x + w)) :
    HasMultiplicativeNorm v L :=
  hasMultiplicativeNorm_of_frequently_hasShiftBound h_ample
    ((eventually_ne_atTop 0).and h_ev).frequently

/-- To show `HasMultiplicativeNorm v L`, it suffices that for a single ample datum `(B₀, χ₀)`,
there exists `a₀ : ℕ` such that the unit-constant shift bound holds for `(a • B₀, χ₀ ^ a)` for
all `a ≥ a₀`. -/
theorem hasMultiplicativeNorm_of_forall_ge_hasShiftBound
    {V : Type} [FinComplexSpace V] {L : Submodule ℤ V} [IsFullRankLattice L]
    {v : Valuation ℂ ℝ≥0} {B₀ : LatticeForm L} {χ₀ : V → ℂ}
    (h_ample : IsAmpleType B₀ χ₀)
    (h_ge : ∃ a₀ : ℕ, ∀ a ≥ a₀, ∀ w : torsionPoints L,
      ∀ f ∈ (a • B₀).thetaSpace (χ₀ ^ a), ∀ y : torsionPoints L,
      (a • B₀).sizeAt v f y ^ 2 ≤
        ⨆ x : torsionPoints L, (a • B₀).sizeAt v f x * (a • B₀).sizeAt v f (x + w)) :
    HasMultiplicativeNorm v L := by
  obtain ⟨a₀, ha₀⟩ := h_ge
  exact hasMultiplicativeNorm_of_eventually_hasShiftBound h_ample (eventually_atTop.mpr ⟨a₀, ha₀⟩)

end New.ThetaTori

end
