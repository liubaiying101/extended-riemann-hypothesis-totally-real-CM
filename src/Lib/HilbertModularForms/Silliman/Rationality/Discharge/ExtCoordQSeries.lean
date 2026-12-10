module

public import Lib.HilbertModularForms.Geometry.Engine.RMCuspChartIso
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtEvenQSeries
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtSepQSeries
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar

/-!
# Coordinate `q`-Series for `RMExtNullClosure`

1. Defines `rmExtCoordQSeries`, `rmExtDenomQSeries` (unit), and `rmExtRatioQSeries` inside
   `FormalRingQ0 (rmExtQLattice ep) (rmExtCuspUnitSubgroup ep) _ R` over any `[CommRing R]`.
2. Proves Galois/ring-hom covariance (`rmExtCoordQSeries_map`, `rmExtRatioQSeries_map`),
   `FormalRingQ0`-membership, and complex convergence (`isConvergentQSeries_rmExtCoordQSeries`).
-/

@[expose] public section

noncomputable section

open Complex NumberField NumberField.InfinitePlace Submodule TauCeti
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped Real nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section ExtCoordQSeries

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

/-- Formal `q`-series of coordinate `j : ExtIndex ep` of `C_ext` in `FormalQSeries F (rmExtQLattice ep) R`. -/
def rmExtCoordQSeries (ep : ExtParams P 𝔫 cl) (j : ExtIndex ep) {R : Type*} [CommRing R]
    (ζ_aug ζ_ev ζ_sep : Rˣ) : FormalQSeries F (rmExtQLattice ep) R :=
  match j with
  | Sum.inl j₀ => formalQSeriesOfLe (rmAugQLattice_le_rmExtQLattice ep) R
      (rmAugNullNumQSeries (P.t cl) ep.he odd_one ep.hr' j₀ ζ_aug)
  | Sum.inr (Sum.inl s) => (formalQSeriesOfLe (rmEvenQLattice_le_rmExtQLattice ep) R
      (rmEvenThetaBaseQSeries ep s ζ_ev)) ^ (4 * 2 ^ Module.finrank ℚ F)
  | Sum.inr (Sum.inr p) => formalQSeriesOfLe (rmSepQLattice_le_rmExtQLattice ep) R
      (rmSepThetaBaseQSeries ep p.1 ζ_sep) *
      (formalQSeriesOfLe (rmSepQLattice_le_rmExtQLattice ep) R
        (rmSepThetaBaseQSeries ep p.2 ζ_sep)) ^ (4 * 2 ^ Module.finrank ℚ F - 1)

/-- Denominator coordinate `j = Sum.inl (Sum.inl 0)` of `C_ext`. -/
def rmExtDenomQSeries (ep : ExtParams P 𝔫 cl) {R : Type*} [CommRing R]
    (ζ_aug ζ_ev ζ_sep : Rˣ) : FormalQSeries F (rmExtQLattice ep) R :=
  rmExtCoordQSeries ep (Sum.inl (Sum.inl 0)) ζ_aug ζ_ev ζ_sep

theorem isUnit_rmExtDenomQSeries (ep : ExtParams P 𝔫 cl) {R : Type*} [CommRing R]
    (ζ_aug ζ_ev ζ_sep : Rˣ) : IsUnit (rmExtDenomQSeries ep ζ_aug ζ_ev ζ_sep) :=
  (isUnit_rmAugNullDenomQSeries (P.t cl) ep.he odd_one ep.hr' ζ_aug).map _

/-- Extended theta-null ratio `q`-series `rmExtCoordQSeries / rmExtDenomQSeries`. -/
def rmExtRatioQSeries (ep : ExtParams P 𝔫 cl) (j : ExtIndex ep) {R : Type*} [CommRing R]
    (ζ_aug ζ_ev ζ_sep : Rˣ) : FormalQSeries F (rmExtQLattice ep) R :=
  rmExtCoordQSeries ep j ζ_aug ζ_ev ζ_sep *
    ↑((isUnit_rmExtDenomQSeries ep ζ_aug ζ_ev ζ_sep).unit⁻¹)

private lemma formalQSeriesOfLe_map {M₁ M₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hle : (M₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ M₂) {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (f : FormalQSeries F M₁ R) :
    TateCuspData.mapFormalQSeries φ (formalQSeriesOfLe hle R f) =
      formalQSeriesOfLe hle S (TateCuspData.mapFormalQSeries φ f) := by
  classical
  ext ν
  simp only [TateCuspData.mapFormalQSeries, formalQSeriesOfLe, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk]
  split_ifs <;> simp

theorem rmExtCoordQSeries_map (ep : ExtParams P 𝔫 cl) (j : ExtIndex ep)
    {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (ζ_aug ζ_ev ζ_sep : Rˣ) :
    TateCuspData.mapFormalQSeries φ (rmExtCoordQSeries ep j ζ_aug ζ_ev ζ_sep) =
      rmExtCoordQSeries ep j (Units.map φ.toMonoidHom ζ_aug) (Units.map φ.toMonoidHom ζ_ev)
        (Units.map φ.toMonoidHom ζ_sep) := by
  rcases j with (s | ⟨⟩) | s | p
  · dsimp only [rmExtCoordQSeries, rmAugNullNumQSeries]
    rw [formalQSeriesOfLe_map, map_pow, rmThetaQLatticeToAug_map, rmLevelThetaNullQSeries_map]
  · dsimp only [rmExtCoordQSeries, rmAugNullNumQSeries]
    rw [formalQSeriesOfLe_map, rmAugE0QSeries_map]
  · dsimp only [rmExtCoordQSeries]
    rw [map_pow, formalQSeriesOfLe_map, rmEvenThetaBaseQSeries_map]
  · dsimp only [rmExtCoordQSeries]
    rw [map_mul, map_pow, formalQSeriesOfLe_map, formalQSeriesOfLe_map,
      rmSepThetaBaseQSeries_map, rmSepThetaBaseQSeries_map]

theorem rmExtRatioQSeries_map (ep : ExtParams P 𝔫 cl) (j : ExtIndex ep)
    {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (ζ_aug ζ_ev ζ_sep : Rˣ) :
    TateCuspData.mapFormalQSeries φ (rmExtRatioQSeries ep j ζ_aug ζ_ev ζ_sep) =
      rmExtRatioQSeries ep j (Units.map φ.toMonoidHom ζ_aug) (Units.map φ.toMonoidHom ζ_ev)
        (Units.map φ.toMonoidHom ζ_sep) := by
  let Φ := TateCuspData.mapFormalQSeries (M := rmExtQLattice ep) φ
  have hden : Φ (rmExtDenomQSeries ep ζ_aug ζ_ev ζ_sep) =
      rmExtDenomQSeries ep (Units.map φ.toMonoidHom ζ_aug) (Units.map φ.toMonoidHom ζ_ev)
        (Units.map φ.toMonoidHom ζ_sep) :=
    rmExtCoordQSeries_map ep (Sum.inl (Sum.inl 0)) φ ζ_aug ζ_ev ζ_sep
  have hinv : Φ ↑((isUnit_rmExtDenomQSeries ep ζ_aug ζ_ev ζ_sep).unit⁻¹) =
      ↑((isUnit_rmExtDenomQSeries ep (Units.map φ.toMonoidHom ζ_aug)
        (Units.map φ.toMonoidHom ζ_ev) (Units.map φ.toMonoidHom ζ_sep)).unit⁻¹) := by
    have h1 : Φ ↑((isUnit_rmExtDenomQSeries ep ζ_aug ζ_ev ζ_sep).unit⁻¹) *
        rmExtDenomQSeries ep (Units.map φ.toMonoidHom ζ_aug) (Units.map φ.toMonoidHom ζ_ev)
          (Units.map φ.toMonoidHom ζ_sep) = 1 := by
      rw [← hden, ← map_mul, (isUnit_rmExtDenomQSeries ep ζ_aug ζ_ev ζ_sep).val_inv_mul, map_one]
    calc Φ ↑((isUnit_rmExtDenomQSeries ep ζ_aug ζ_ev ζ_sep).unit⁻¹)
        = Φ ↑((isUnit_rmExtDenomQSeries ep ζ_aug ζ_ev ζ_sep).unit⁻¹) *
            (rmExtDenomQSeries ep (Units.map φ.toMonoidHom ζ_aug) (Units.map φ.toMonoidHom ζ_ev)
              (Units.map φ.toMonoidHom ζ_sep) *
              ↑((isUnit_rmExtDenomQSeries ep (Units.map φ.toMonoidHom ζ_aug)
                (Units.map φ.toMonoidHom ζ_ev) (Units.map φ.toMonoidHom ζ_sep)).unit⁻¹)) := by
          rw [(isUnit_rmExtDenomQSeries ep _ _ _).mul_val_inv, mul_one]
      _ = _ := by rw [← mul_assoc, h1, one_mul]
  change Φ (rmExtCoordQSeries ep j ζ_aug ζ_ev ζ_sep *
      ↑((isUnit_rmExtDenomQSeries ep ζ_aug ζ_ev ζ_sep).unit⁻¹)) = _
  rw [map_mul, rmExtCoordQSeries_map, hinv]; rfl

private lemma formalQSeriesOfLe_mem_formalRingQ0 {M₁ M₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hle : (M₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ M₂)
    {U₁ U₂ : Subgroup (𝓞 F)ˣ} (hU_le : U₂ ≤ U₁)
    (hU₁ : U₁ ≤ NumberField.totallyPositiveIntegerUnits (K := F))
    (hU₂ : U₂ ≤ NumberField.totallyPositiveIntegerUnits (K := F))
    {R : Type*} [CommRing R] {f : FormalQSeries F M₁ R}
    (hf : f ∈ FormalRingQ0 M₁ U₁ hU₁ R) :
    formalQSeriesOfLe hle R f ∈ FormalRingQ0 M₂ U₂ hU₂ R := fun u ↦ by
  classical
  ext ν
  have hm : ((u.1⁻¹ : (𝓞 F)ˣ) : F) * ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) ↔
      ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h' := Submodule.smul_mem _ (u.1 : 𝓞 F) h
      rwa [Algebra.smul_def, ← mul_assoc,
        show algebraMap (𝓞 F) F (u.1 : 𝓞 F) * algebraMap (𝓞 F) F ((u.1⁻¹ : (𝓞 F)ˣ) : 𝓞 F) = 1 by
          rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one],
        one_mul] at h'
    · simpa [Algebra.smul_def] using Submodule.smul_mem _ ((u.1⁻¹ : (𝓞 F)ˣ) : 𝓞 F) h
  change (if h : _ then f.coeff ⟨_, h, (PosSupport.smulUnit u.1⁻¹ (inv_mem (hU₂ u.2)) ν).2.2⟩ else 0) =
    if h : _ then f.coeff ⟨ν.1, h, ν.2.2⟩ else 0
  by_cases h1 : (PosSupport.smulUnit u.1⁻¹ (inv_mem (hU₂ u.2)) ν).1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F)
  · by_cases h2 : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F)
    · simp only [h1, ↓reduceDIte, h2]
      exact congrArg (fun s : FormalQSeries F M₁ R ↦ s.coeff ⟨ν.1, h2, ν.2.2⟩) (hf ⟨u.1, hU_le u.2⟩)
    · exact absurd (hm.mp h1) h2
  · by_cases h2 : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F)
    · exact absurd (hm.mpr h2) h1
    · simp [h1, h2]

private lemma inv_mem_formalRingQ0_ext {M U hU R} [CommRing R] {f : FormalQSeries F M R}
    (hf : f ∈ FormalRingQ0 M U hU R) (hu : IsUnit f) :
    ((hu.unit⁻¹ : (FormalQSeries F M R)ˣ) : FormalQSeries F M R) ∈ FormalRingQ0 M U hU R := fun u ↦ by
  have h1 := congrArg (FormalQSeries.smulUnit u.1 (hU u.2)) hu.mul_val_inv
  rw [map_mul, map_one, hf u] at h1
  have h2 := congrArg (((hu.unit⁻¹ : (FormalQSeries F M R)ˣ) : FormalQSeries F M R) * ·) h1
  rwa [← mul_assoc, hu.val_inv_mul, one_mul, mul_one] at h2

theorem rmExtCoordQSeries_mem_formalRingQ0 (ep : ExtParams P 𝔫 cl) (j : ExtIndex ep)
    {R : Type*} [CommRing R] {ζ_aug ζ_ev ζ_sep : Rˣ}
    (hζ_aug : ζ_aug ^ Nat.card (RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1)) = 1)
    (hζ_ev : ζ_ev ^ extEvenPhaseOrder ep = 1)
    (hζ_sep : ζ_sep ^ extSepPhaseOrder ep = 1) :
    rmExtCoordQSeries ep j ζ_aug ζ_ev ζ_sep ∈
      FormalRingQ0 (rmExtQLattice ep) (rmExtCuspUnitSubgroup ep)
        (rmExtCuspUnitSubgroup_le_totPos ep) R := by
  rcases j with j₀ | s | p
  · refine formalQSeriesOfLe_mem_formalRingQ0 (rmAugQLattice_le_rmExtQLattice ep)
      (rmExtCuspUnitSubgroup_le_aug ep)
      (rmAugCuspUnitSubgroup_le_totPos (P.t cl) ep.e 1 ep.r')
      (rmExtCuspUnitSubgroup_le_totPos ep) ?_
    have : Finite (RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1)) := ep.instFiniteAug
    let S := FormalRingQ0 (rmAugQLattice (P.t cl) ep.he odd_one ep.hr')
      (rmAugCuspUnitSubgroup (P.t cl) ep.e 1 ep.r')
      (rmAugCuspUnitSubgroup_le_totPos (P.t cl) ep.e 1 ep.r') R
    rcases j₀ with s₀ | ⟨⟩
    · exact pow_mem (formalQSeriesOfLe_mem_formalRingQ0 _ le_rfl
        (rmAugCuspUnitSubgroup_le_totPos (P.t cl) ep.e 1 ep.r')
        (rmAugCuspUnitSubgroup_le_totPos (P.t cl) ep.e 1 ep.r')
        (rmLevelThetaNullQSeries_mem_formalRingQ0 (P.t cl) ep.he odd_one ep.hr' s₀ hζ_aug)) _
    · classical
      let := @Fintype.ofFinite _ (finite_rmTwoTorsionIndex (P.t cl))
      let p : Polynomial S := ∏ δ : RMTwoTorsionIndex (P.t cl),
        (Polynomial.X - Polynomial.C ⟨_, rmTwoTorsionTheta4QSeries_mem_formalRingQ0
          (P.t cl) ep.he odd_one ep.hr' δ R⟩)
      have hmem : S.subtype (p.coeff (2 ^ (2 * Module.finrank ℚ F) - 2 ^ Module.finrank ℚ F)) ∈ S :=
        (p.coeff _).2
      rw [← Polynomial.coeff_map S.subtype] at hmem
      convert hmem using 1
      simp [p, Polynomial.map_prod, rmAugNullNumQSeries, rmAugE0QSeries]
  · refine pow_mem (formalQSeriesOfLe_mem_formalRingQ0 (rmEvenQLattice_le_rmExtQLattice ep)
      le_rfl _ _ (rmEvenThetaBaseQSeries_mem_formalRingQ0 ep s hζ_ev)) _
  · exact Subring.mul_mem _
      (formalQSeriesOfLe_mem_formalRingQ0 (rmSepQLattice_le_rmExtQLattice ep)
        le_rfl _ _ (rmSepThetaBaseQSeries_mem_formalRingQ0 ep p.1 hζ_sep))
      (pow_mem (formalQSeriesOfLe_mem_formalRingQ0 (rmSepQLattice_le_rmExtQLattice ep)
        le_rfl _ _ (rmSepThetaBaseQSeries_mem_formalRingQ0 ep p.2 hζ_sep)) _)

theorem rmExtRatioQSeries_mem_formalRingQ0 (ep : ExtParams P 𝔫 cl) (j : ExtIndex ep)
    {R : Type*} [CommRing R] {ζ_aug ζ_ev ζ_sep : Rˣ}
    (hζ_aug : ζ_aug ^ Nat.card (RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1)) = 1)
    (hζ_ev : ζ_ev ^ extEvenPhaseOrder ep = 1)
    (hζ_sep : ζ_sep ^ extSepPhaseOrder ep = 1) :
    rmExtRatioQSeries ep j ζ_aug ζ_ev ζ_sep ∈
      FormalRingQ0 (rmExtQLattice ep) (rmExtCuspUnitSubgroup ep)
        (rmExtCuspUnitSubgroup_le_totPos ep) R :=
  Subring.mul_mem _ (rmExtCoordQSeries_mem_formalRingQ0 ep j hζ_aug hζ_ev hζ_sep)
    (inv_mem_formalRingQ0_ext
      (rmExtCoordQSeries_mem_formalRingQ0 ep (Sum.inl (Sum.inl 0)) hζ_aug hζ_ev hζ_sep)
      (isUnit_rmExtDenomQSeries ep ζ_aug ζ_ev ζ_sep))

private lemma isConvergentQSeries_formalQSeriesOfLe {M₁ M₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hle : (M₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ M₂)
    {f : FormalQSeries F M₁ ℂ} {Ffn : HilbertHalfSpace F → ℂ}
    (hf : IsConvergentQSeries f Ffn) :
    IsConvergentQSeries (formalQSeriesOfLe hle ℂ f) Ffn := fun τ ↦ by
  classical
  let ι : PosSupport M₁ → PosSupport M₂ := fun ν ↦ ⟨ν.1, hle ν.2.1, ν.2.2⟩
  have hι : Function.Injective ι := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  have h1 : ∀ ν ∉ Set.range ι, ‖(formalQSeriesOfLe hle ℂ f).coeff ν * eF ν.1 τ‖ = 0 := fun ν hν ↦ by
    simp [formalQSeriesOfLe, show ν.1 ∉ (M₁ : FractionalIdeal (𝓞 F)⁰ F) from
      fun h ↦ hν ⟨⟨ν.1, h, ν.2.2⟩, rfl⟩]
  have h2 : ∀ ν ∉ Set.range ι, (formalQSeriesOfLe hle ℂ f).coeff ν * eF ν.1 τ = 0 := fun ν hν ↦ by
    simp [formalQSeriesOfLe, show ν.1 ∉ (M₁ : FractionalIdeal (𝓞 F)⁰ F) from
      fun h ↦ hν ⟨⟨ν.1, h, ν.2.2⟩, rfl⟩]
  refine ⟨(hι.summable_iff h1).mp ((hf τ).1.congr fun ν ↦ by
    simp [formalQSeriesOfLe, ι, ν.2.1]), ?_⟩
  exact (hι.hasSum_iff h2).mp ((hf τ).2.congr_fun fun ν ↦ by
    simp [formalQSeriesOfLe, ι, ν.2.1])

theorem isConvergentQSeries_rmExtCoordQSeries (ep : ExtParams P 𝔫 cl) (j : ExtIndex ep) :
    IsConvergentQSeries
      (rmExtCoordQSeries ep j (zetaLevelComplex (P.t cl) ep.e 1 ep.r')
        (zetaEvenComplex ep) (zetaSepComplex ep))
      (fun τ ↦ rmExtNullCoords ep τ j) := by
  rcases j with j₀ | s | p
  · exact isConvergentQSeries_formalQSeriesOfLe (rmAugQLattice_le_rmExtQLattice ep)
      (isConvergentQSeries_rmAugNullNum (P.t cl) ep.he odd_one ep.hr' j₀)
  · exact (isConvergentQSeries_formalQSeriesOfLe (rmEvenQLattice_le_rmExtQLattice ep)
      (hasSum_rmThetaAb_eq_qSeries ep s)).pow _
  · exact hasSum_formalQSeries_mul
      (isConvergentQSeries_formalQSeriesOfLe (rmSepQLattice_le_rmExtQLattice ep)
        (hasSum_rmSepThetaAb_eq_qSeries ep p.1))
      ((isConvergentQSeries_formalQSeriesOfLe (rmSepQLattice_le_rmExtQLattice ep)
        (hasSum_rmSepThetaAb_eq_qSeries ep p.2)).pow _)

end ExtCoordQSeries

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
