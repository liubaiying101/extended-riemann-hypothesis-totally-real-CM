module

public import Lib.HilbertModularForms.Geometry.Engine.FormalRingQ0Lat
public import Lib.HilbertModularForms.Geometry.Engine.RMTrueAugCuspSeries
import Lib.HilbertModularForms.Geometry.Engine.RMTrueAugE0Support
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# True-Lattice `FormalRingQ0Lat` Embedding of Augmented Theta-Null Ratios & Cusp Stalk

1. `formalRingQ0OfLe` and `rmAugToCongDualQ0`: canonical inclusion of `FormalRingQ0` along
   `rmAugQLattice ≤ rmThetaCongDualLat`.
2. `rmAugNullRatioQSeries_mem_trueDualLat`: proves that over ANY `CommRing R` (`ζ : Rˣ` with
   `ζ ^ #T = 1`), the true Fourier ratios `rmAugNullRatioQSeries P he hn hr j ζ` lie in
   `FormalRingQ0Lat (rmThetaDualLat P e n r) (rmThetaCongDualLat ...)`.
3. `rmAugNullChartToFormalRingQ0Lat`, `rmAugNullStalkToFormalRingQ0Lat`, and the continuous
   adic lift `rmAugNullAdicLiftToFormalRingQ0Lat` at the cusp `c₀` of `C0 : RMAugNullClosure`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry IsLocalRing NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.RMModuli
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

section TrueAugNullQSeries

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Canonical ring homomorphism `FormalRingQ0 M₁ U hU R →+* FormalRingQ0 M₂ U hU R`
for an inclusion `M₁ ≤ M₂` of fractional ideals. -/
def formalRingQ0OfLe {M₁ M₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (h12 : (M₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ M₂)
    (U : Subgroup (𝓞 F)ˣ) (hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F))
    (R : Type*) [CommRing R] :
    FormalRingQ0 M₁ U hU R →+* FormalRingQ0 M₂ U hU R where
  toFun f := ⟨formalQSeriesOfLe h12 R f.1, fun u ↦ by
    classical
    ext ν
    have hm : ((u.1⁻¹ : (𝓞 F)ˣ) : F) * ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) ↔
        ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) := by
      constructor
      · intro h
        have h' := Submodule.smul_mem _ (u.1 : 𝓞 F) h
        rw [Algebra.smul_def, ← mul_assoc,
          show algebraMap (𝓞 F) F (u.1 : 𝓞 F) * algebraMap (𝓞 F) F ((u.1⁻¹ : (𝓞 F)ˣ) : 𝓞 F) =
            1 from by rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one],
          one_mul] at h'
        exact h'
      · intro h
        simpa [Algebra.smul_def] using Submodule.smul_mem _ ((u.1⁻¹ : (𝓞 F)ˣ) : 𝓞 F) h
    change (if h : _ then f.1.coeff
        ⟨_, h, (PosSupport.smulUnit u.1⁻¹ (inv_mem (hU u.2)) ν).2.2⟩ else 0) =
      if h : _ then f.1.coeff ⟨ν.1, h, ν.2.2⟩ else 0
    by_cases h1 : (PosSupport.smulUnit u.1⁻¹ (inv_mem (hU u.2)) ν).1 ∈
        (M₁ : FractionalIdeal (𝓞 F)⁰ F)
    · by_cases h2 : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F)
      · simp [h1, h2]
        exact congrArg (fun s : FormalQSeries F M₁ R ↦ s.coeff ⟨ν.1, h2, ν.2.2⟩) (f.2 u)
      · exact absurd (hm.mp h1) h2
    · by_cases h2 : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F)
      · exact absurd (hm.mpr h2) h1
      · simp [h1, h2]⟩
  map_one' := Subtype.ext (map_one _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

open Classical in
theorem formalRingQ0OfLe_constCoeff {M₁ M₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (h12 : (M₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ M₂)
    (U : Subgroup (𝓞 F)ˣ) (hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F))
    {R : Type*} [CommRing R] (f : FormalRingQ0 M₁ U hU R) :
    (formalRingQ0OfLe h12 U hU R f).1.coeff (PosSupport.zero M₂) =
      f.1.coeff (PosSupport.zero M₁) := by
  change (if h : _ then f.1.coeff ⟨(PosSupport.zero M₂).1, h, (PosSupport.zero M₂).2.2⟩ else 0) =
    _
  simp [PosSupport.zero, FractionalIdeal.zero_mem]

/-- Pushforward of `rmAugQLattice P he hn hr` into `rmThetaCongDualLat` inside `FormalRingQ0`. -/
def rmAugToCongDualQ0 (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (R : Type*) [CommRing R] :
    FormalRingQ0 (rmAugQLattice P he hn hr) (rmAugCuspUnitSubgroup P e n r)
        (rmAugCuspUnitSubgroup_le_totPos P e n r) R →+*
      FormalRingQ0
        (rmThetaCongDualLat P hn.pos.ne' hr.pos.ne'
          (odd_polDegree_of_isOddPolChoice he).pos.ne')
        (rmAugCuspUnitSubgroup P e n r) (rmAugCuspUnitSubgroup_le_totPos P e n r) R :=
  formalRingQ0OfLe (rmAugQLattice_le_rmThetaCongDualLat P he hn hr)
    (rmAugCuspUnitSubgroup P e n r) (rmAugCuspUnitSubgroup_le_totPos P e n r) R

private lemma rmAugE0QSeries_mem_formalRingQ0 (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (R : Type*) [CommRing R] :
    rmAugE0QSeries P he hn hr R ∈
      FormalRingQ0 (rmAugQLattice P he hn hr) (rmAugCuspUnitSubgroup P e n r)
        (rmAugCuspUnitSubgroup_le_totPos P e n r) R := by
  classical
  let := @Fintype.ofFinite _ (finite_rmTwoTorsionIndex P)
  let S := FormalRingQ0 (rmAugQLattice P he hn hr) (rmAugCuspUnitSubgroup P e n r)
    (rmAugCuspUnitSubgroup_le_totPos P e n r) R
  let p : Polynomial S := ∏ δ : RMTwoTorsionIndex P,
    (Polynomial.X - Polynomial.C ⟨_, rmTwoTorsionTheta4QSeries_mem_formalRingQ0 P he hn hr δ R⟩)
  have hmem : S.subtype (p.coeff (2 ^ (2 * Module.finrank ℚ F) - 2 ^ Module.finrank ℚ F)) ∈ S :=
    (p.coeff _).2
  rw [← Polynomial.coeff_map S.subtype] at hmem
  convert hmem using 1
  simp [p, Polynomial.map_prod, rmAugE0QSeries]

/-- Over ANY `CommRing R`, the image of `rmAugNullRatioQSeries P he hn hr j ζ` in
`FormalRingQ0 (rmThetaCongDualLat ...)` has support contained in the true dual lattice
`rmThetaDualLat P e n r`. -/
theorem rmAugNullRatioQSeries_mem_trueDualLat (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (j : RMLevelIndex P e (r * r * n) ⊕ Unit) {R : Type*} [CommRing R] {ζ : Rˣ}
    (hζ : ζ ^ Nat.card (RMLevelIndex P e (r * r * n)) = 1) :
    rmAugToCongDualQ0 P he hn hr R
        ⟨rmAugNullRatioQSeries P he hn hr j ζ,
          rmAugNullRatioQSeries_mem_formalRingQ0 P he hn hr j hζ⟩ ∈
      FormalRingQ0Lat (rmThetaDualLat P e n r)
        (rmThetaCongDualLat P hn.pos.ne' hr.pos.ne'
          (odd_polDegree_of_isOddPolChoice he).pos.ne')
        (rmThetaDualLat_le_rmThetaCongDualLat P he.1 hn.pos.ne' hr.pos.ne'
          (odd_polDegree_of_isOddPolChoice he).pos.ne')
        (rmAugCuspUnitSubgroup P e n r) (rmAugCuspUnitSubgroup_le_totPos P e n r)
        (rmAugCuspUnitSubgroup_stab_rmThetaDualLat P e n r) R := by
  classical
  have hN0 : r * r * n ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  have hle_theta : (rmThetaQLattice P he.2.1 hN0 : FractionalIdeal (𝓞 F)⁰ F) ≤
      rmThetaCongDualLat P hn.pos.ne' hr.pos.ne'
        (odd_polDegree_of_isOddPolChoice he).pos.ne' :=
    (rmThetaQLattice_le_rmAugQLattice P he hn hr).trans
      (rmAugQLattice_le_rmThetaCongDualLat P he hn hr)
  let Φθ := formalRingQ0OfLe hle_theta
    (rmAugCuspUnitSubgroup P e n r) (rmAugCuspUnitSubgroup_le_totPos P e n r) R
  let Φθaug := formalRingQ0OfLe (rmThetaQLattice_le_rmAugQLattice P he hn hr)
    (rmAugCuspUnitSubgroup P e n r) (rmAugCuspUnitSubgroup_le_totPos P e n r) R
  let Φaug := rmAugToCongDualQ0 P he hn hr R
  let L_ring := FormalRingQ0Lat (rmThetaDualLat P e n r)
    (rmThetaCongDualLat P hn.pos.ne' hr.pos.ne' (odd_polDegree_of_isOddPolChoice he).pos.ne')
    (rmThetaDualLat_le_rmThetaCongDualLat P he.1 hn.pos.ne' hr.pos.ne'
      (odd_polDegree_of_isOddPolChoice he).pos.ne')
    (rmAugCuspUnitSubgroup P e n r) (rmAugCuspUnitSubgroup_le_totPos P e n r)
    (rmAugCuspUnitSubgroup_stab_rmThetaDualLat P e n r) R
  have hθ_mem (s : RMLevelIndex P e (r * r * n)) :
      Φθ ⟨rmLevelThetaNullQSeries P he hn hr s ζ,
        rmLevelThetaNullQSeries_mem_formalRingQ0 P he hn hr s hζ⟩ ∈ L_ring := fun ν hν ↦ by
    change (if h : _ then (rmLevelThetaNullQSeries P he hn hr s ζ).coeff ⟨ν.1, h, ν.2.2⟩ else 0) =
      0
    split_ifs with h
    · exact rmLevelThetaNullQSeries_coeff_eq_zero_of_notMem_rmThetaDualLat P he hn hr s ζ hν
    · rfl
  have hθ_comp (s : RMLevelIndex P e (r * r * n)) :
      Φaug (Φθaug ⟨rmLevelThetaNullQSeries P he hn hr s ζ,
          rmLevelThetaNullQSeries_mem_formalRingQ0 P he hn hr s hζ⟩) =
        Φθ ⟨rmLevelThetaNullQSeries P he hn hr s ζ,
          rmLevelThetaNullQSeries_mem_formalRingQ0 P he hn hr s hζ⟩ := by
    refine Subtype.ext (FormalQSeries.ext (funext fun ν ↦ ?_))
    by_cases h' : ν.1 ∈ (rmThetaQLattice P he.2.1 hN0 : FractionalIdeal (𝓞 F)⁰ F)
    · have h : ν.1 ∈ (rmAugQLattice P he hn hr : FractionalIdeal (𝓞 F)⁰ F) :=
        rmThetaQLattice_le_rmAugQLattice P he hn hr h'
      simp [Φaug, rmAugToCongDualQ0, Φθaug, Φθ, formalRingQ0OfLe, formalQSeriesOfLe, h, h']
    · by_cases h : ν.1 ∈ (rmAugQLattice P he hn hr : FractionalIdeal (𝓞 F)⁰ F) <;>
        simp [Φaug, rmAugToCongDualQ0, Φθaug, Φθ, formalRingQ0OfLe, formalQSeriesOfLe, h, h']
  let den_aug : FormalRingQ0 (rmAugQLattice P he hn hr) (rmAugCuspUnitSubgroup P e n r)
      (rmAugCuspUnitSubgroup_le_totPos P e n r) R :=
    (Φθaug ⟨rmLevelThetaNullQSeries P he hn hr 0 ζ,
      rmLevelThetaNullQSeries_mem_formalRingQ0 P he hn hr 0 hζ⟩) ^ (4 * 2 ^ Module.finrank ℚ F)
  have hden_val : den_aug.1 = rmAugNullDenomQSeries P he hn hr ζ := rfl
  have hden_mem : Φaug den_aug ∈ L_ring := by
    rw [show Φaug den_aug = (Φθ ⟨rmLevelThetaNullQSeries P he hn hr 0 ζ,
        rmLevelThetaNullQSeries_mem_formalRingQ0 P he hn hr 0 hζ⟩) ^ (4 * 2 ^ Module.finrank ℚ F)
      from by dsimp [den_aug]; rw [map_pow, hθ_comp]]
    exact Subring.pow_mem L_ring (hθ_mem 0) _
  have hden_const : (⟨Φaug den_aug, hden_mem⟩ : L_ring).1.1.coeff (PosSupport.zero _) = 1 := by
    change (Φaug den_aug).1.coeff (PosSupport.zero _) = 1
    dsimp [Φaug, rmAugToCongDualQ0]
    rw [formalRingQ0OfLe_constCoeff, hden_val]
    dsimp [rmAugNullDenomQSeries]
    change FormalQSeries.constCoeffHom
      (rmThetaQLatticeToAug P he hn hr R (rmLevelThetaNullQSeries P he hn hr 0 ζ) ^
        (4 * 2 ^ Module.finrank ℚ F)) = 1
    rw [map_pow]
    change (rmThetaQLatticeToAug P he hn hr R
      (rmLevelThetaNullQSeries P he hn hr 0 ζ)).coeff (PosSupport.zero _) ^ _ = 1
    rw [rmThetaQLatticeToAug_constCoeff, rmLevelThetaNullQSeries_constCoeff_zero, one_pow]
  have hden_unit : IsUnit (⟨Φaug den_aug, hden_mem⟩ : L_ring) :=
    (isUnit_iff_constCoeff_formalRingQ0Lat _).mpr (by rw [hden_const]; exact isUnit_one)
  let num_aug : FormalRingQ0 (rmAugQLattice P he hn hr) (rmAugCuspUnitSubgroup P e n r)
      (rmAugCuspUnitSubgroup_le_totPos P e n r) R :=
    match j with
    | Sum.inl s => (Φθaug ⟨rmLevelThetaNullQSeries P he hn hr s ζ,
        rmLevelThetaNullQSeries_mem_formalRingQ0 P he hn hr s hζ⟩) ^ (4 * 2 ^ Module.finrank ℚ F)
    | Sum.inr () => ⟨rmAugE0QSeries P he hn hr R, rmAugE0QSeries_mem_formalRingQ0 P he hn hr R⟩
  have hnum_val : num_aug.1 = rmAugNullNumQSeries P he hn hr j ζ := by
    rcases j with s | ⟨⟩ <;> rfl
  have hnum_mem : Φaug num_aug ∈ L_ring := by
    rcases j with s | ⟨⟩
    · rw [show Φaug num_aug = (Φθ ⟨rmLevelThetaNullQSeries P he hn hr s ζ,
          rmLevelThetaNullQSeries_mem_formalRingQ0 P he hn hr s hζ⟩) ^ (4 * 2 ^ Module.finrank ℚ F)
        from by dsimp [num_aug]; rw [map_pow, hθ_comp]]
      exact Subring.pow_mem L_ring (hθ_mem s) _
    · intro ν hν
      change (if h : _ then (rmAugE0QSeries P he hn hr R).coeff ⟨ν.1, h, ν.2.2⟩ else 0) = 0
      split_ifs with h
      · exact rmAugE0QSeries_coeff_eq_zero_of_notMem_rmThetaDualLat P he hn hr R hν
      · rfl
  let rat_aug : FormalRingQ0 (rmAugQLattice P he hn hr) (rmAugCuspUnitSubgroup P e n r)
      (rmAugCuspUnitSubgroup_le_totPos P e n r) R :=
    ⟨rmAugNullRatioQSeries P he hn hr j ζ, rmAugNullRatioQSeries_mem_formalRingQ0 P he hn hr j hζ⟩
  have hmul : Φaug rat_aug * Φaug den_aug = Φaug num_aug := by
    rw [← map_mul]
    exact Subtype.ext (congrArg (formalQSeriesOfLe _ R) (by
      change rat_aug.1 * den_aug.1 = num_aug.1
      rw [hden_val, hnum_val]
      exact rmAugNullRatioQSeries_mul_denom P he hn hr j ζ))
  let inv_elem : L_ring := ↑(hden_unit.unit⁻¹)
  have hinv_cancel : Φaug den_aug * inv_elem.1 = 1 :=
    congrArg Subtype.val hden_unit.mul_val_inv
  have hrat_eq : Φaug rat_aug = (⟨Φaug num_aug, hnum_mem⟩ * inv_elem).1 := by
    calc Φaug rat_aug = Φaug rat_aug * (Φaug den_aug * inv_elem.1) := by
          rw [hinv_cancel, mul_one]
      _ = (Φaug rat_aug * Φaug den_aug) * inv_elem.1 := by ring
      _ = Φaug num_aug * inv_elem.1 := by rw [hmul]
      _ = (⟨Φaug num_aug, hnum_mem⟩ * inv_elem).1 := rfl
  rw [hrat_eq]
  exact (⟨Φaug num_aug, hnum_mem⟩ * inv_elem).2

/-- The exact augmented theta-null ratio `q`-series packaged in `FormalRingQ0Lat`
over ANY commutative ring `R`. -/
def rmAugNullRatioQSeriesLat (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (j : RMLevelIndex P e (r * r * n) ⊕ Unit) {R : Type*} [CommRing R] {ζ : Rˣ}
    (hζ : ζ ^ Nat.card (RMLevelIndex P e (r * r * n)) = 1) :
    FormalRingQ0Lat (rmThetaDualLat P e n r)
      (rmThetaCongDualLat P hn.pos.ne' hr.pos.ne'
        (odd_polDegree_of_isOddPolChoice he).pos.ne')
      (rmThetaDualLat_le_rmThetaCongDualLat P he.1 hn.pos.ne' hr.pos.ne'
      (odd_polDegree_of_isOddPolChoice he).pos.ne')
      (rmAugCuspUnitSubgroup P e n r) (rmAugCuspUnitSubgroup_le_totPos P e n r)
      (rmAugCuspUnitSubgroup_stab_rmThetaDualLat P e n r) R :=
  ⟨rmAugToCongDualQ0 P he hn hr R
    ⟨rmAugNullRatioQSeries P he hn hr j ζ,
      rmAugNullRatioQSeries_mem_formalRingQ0 P he hn hr j hζ⟩,
    rmAugNullRatioQSeries_mem_trueDualLat P he hn hr j hζ⟩

end TrueAugNullQSeries

end Lib.HilbertModularForms.Geometry.Engine
