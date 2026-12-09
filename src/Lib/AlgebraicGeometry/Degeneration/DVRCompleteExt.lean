module

public import Lib.AlgebraicGeometry.Degeneration.DVRNormedField
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.Analysis.Normed.Ring.UnitBall
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.TypeStar

/-!
# DVR Completeness Under Finite Extensions and Spectral-Norm Reduction

Provides helper infrastructure for extending a complete discrete valuation ring `V` along a finite
local DVR extension `V'` and passing to a finite algebraic field extension `F₁ / DVRFrac V' E'`:

1. `Lib.AlgebraicGeometry.Degeneration.isAdicComplete_of_moduleFinite_dvr`:
   `IsAdicComplete (maximalIdeal V') V'` for a module-finite DVR extension `V'/V` of a complete
   DVR `V`.
2. Spectral-norm valuation ring `Subring.unitClosedBall F₁` on a finite extension `F₁` of
   `K := DVRFrac V' E'`, with the local homomorphism `dvrToUnitBall : V' →+* Subring.unitClosedBall F₁`.
3. `Lib.AlgebraicGeometry.Degeneration.exists_normalized_unitBall_coords`:
   normed projective coordinate normalization into `Subring.unitClosedBall F₁` and its residue
   field characterization.
4. `Lib.AlgebraicGeometry.Degeneration.exists_finite_field_ext_roots`:
   existence of a finite field extension `F₁ / E'` splitting a finite set of polynomials, adjoining
   `M`-th roots of finitely many units, and containing a primitive `M`-th root of unity.
-/

@[expose] public section
noncomputable section

namespace Lib.AlgebraicGeometry.Degeneration

open IsLocalRing Polynomial

section DVRCompleteness

/-- A module-finite DVR extension `V'` of a complete DVR `V` is adically complete at its own
maximal ideal. -/
theorem isAdicComplete_of_moduleFinite_dvr (V V' : Type*) [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V]
    [CommRing V'] [IsDomain V'] [IsDiscreteValuationRing V']
    [Algebra V V'] [Module.Finite V V'] :
    IsAdicComplete (maximalIdeal V') V' :=
  isAdicComplete_of_moduleFinite_local V V'

end DVRCompleteness

section SpectralNormExtension

variable (K F₁ : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [Field F₁] [Algebra K F₁] [Algebra.IsAlgebraic K F₁]

/-- An algebraic extension `F₁` of a complete ultrametric nontrivially normed field `K`, equipped
with `spectralNorm.normedField K F₁`, has ultrametric distance. -/
theorem isUltrametricDist_spectralNorm :
    letI := spectralNorm.normedField K F₁
    IsUltrametricDist F₁ :=
  letI := spectralNorm.normedField K F₁
  IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm fun a b ↦
    isNonarchimedean_spectralNorm (K := K) (L := F₁) a b

/-- A finite-dimensional extension `F₁` of a complete ultrametric nontrivially normed field `K`,
equipped with `spectralNorm.normedField K F₁`, is a complete metric space. -/
theorem completeSpace_spectralNorm [FiniteDimensional K F₁] :
    letI := spectralNorm.normedField K F₁
    CompleteSpace F₁ :=
  letI := spectralNorm.normedField K F₁
  spectralNorm.completeSpace K F₁

end SpectralNormExtension

section UnitClosedBallHom

variable (V' E' F₁ : Type*) [CommRing V'] [IsDomain V'] [IsDiscreteValuationRing V']
  [Field E'] [Algebra V' E'] [IsFractionRing V' E']
  [NormedField F₁] [IsUltrametricDist F₁] [NormedAlgebra (DVRFrac V' E') F₁]

/-- The canonical ring homomorphism from a DVR `V'` into the closed unit ball
`Subring.unitClosedBall F₁` of any normed `(DVRFrac V' E')`-algebra `F₁`. -/
def dvrToUnitBall : V' →+* Subring.unitClosedBall F₁ where
  toFun a :=
    ⟨algebraMap (DVRFrac V' E') F₁ (algebraMap V' (DVRFrac V' E') a),
      Subring.mem_unitClosedBall.mpr <| by
        rw [norm_algebraMap']
        exact norm_algebraMap_le_one a⟩
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

@[simp]
theorem coe_dvrToUnitBall (a : V') :
    (dvrToUnitBall V' E' F₁ a : F₁) =
      algebraMap (DVRFrac V' E') F₁ (algebraMap V' (DVRFrac V' E') a) :=
  rfl

@[simp]
theorem norm_coe_dvrToUnitBall (a : V') :
    ‖(dvrToUnitBall V' E' F₁ a : F₁)‖ = ‖algebraMap V' (DVRFrac V' E') a‖ := by
  rw [coe_dvrToUnitBall, norm_algebraMap']

variable {V' E' F₁}

/-- When `F₁` is an ultrametric normed `(DVRFrac V' E')`-field, `dvrToUnitBall` is a local
homomorphism. -/
instance isLocalHom_dvrToUnitBall : IsLocalHom (dvrToUnitBall V' E' F₁) := by
  refine ⟨fun a ha ↦ ?_⟩
  rw [TauCeti.isUnit_unitClosedBall_iff_norm_eq_one, coe_dvrToUnitBall, norm_algebraMap',
    norm_algebraMap_eq_one_iff] at ha
  exact ha

/-- An element of `V'` maps into the maximal ideal of `Subring.unitClosedBall F₁` iff it lies in
`maximalIdeal V'`. -/
theorem dvrToUnitBall_mem_maximalIdeal_iff (a : V') :
    dvrToUnitBall V' E' F₁ a ∈ maximalIdeal (Subring.unitClosedBall F₁) ↔ a ∈ maximalIdeal V' := by
  rw [TauCeti.maximalIdeal_unitClosedBall, TauCeti.mem_unitBallIdeal, coe_dvrToUnitBall,
    norm_algebraMap', norm_algebraMap_lt_one_iff]

/-- Compatibility of `dvrToUnitBall` with an existing `IsScalarTower V' (DVRFrac V' E') F₁`
structure. -/
theorem coe_dvrToUnitBall_of_tower [Algebra V' F₁] [IsScalarTower V' (DVRFrac V' E') F₁] (a : V') :
    (dvrToUnitBall V' E' F₁ a : F₁) = algebraMap V' F₁ a := by
  rw [coe_dvrToUnitBall, ← IsScalarTower.algebraMap_apply V' (DVRFrac V' E') F₁]

/-- Compatibility of `dvrToUnitBall` (under `spectralNorm`) with `IsScalarTower V' E' F₁` when the
`(DVRFrac V' E')`-algebra structure on `F₁` is induced from `Algebra E' F₁` via `WithVal`. -/
theorem coe_dvrToUnitBall_spectralNorm_of_tower {V' E' F₁ : Type*} [CommRing V'] [IsDomain V']
    [IsDiscreteValuationRing V'] [IsAdicComplete (maximalIdeal V') V']
    [Field E'] [Algebra V' E'] [IsFractionRing V' E']
    [Field F₁] [Algebra E' F₁] [Module.Finite E' F₁]
    [Algebra V' F₁] [IsScalarTower V' E' F₁] (a : V') :
    let : NormedField F₁ := spectralNorm.normedField (DVRFrac V' E') F₁
    let : IsUltrametricDist F₁ := isUltrametricDist_spectralNorm (DVRFrac V' E') F₁
    let : NormedAlgebra (DVRFrac V' E') F₁ := spectralNorm.normedAlgebra (DVRFrac V' E') F₁
    (dvrToUnitBall V' E' F₁ a : F₁) = algebraMap V' F₁ a := by
  dsimp only
  rw [coe_dvrToUnitBall, WithVal.algebraMap_left_apply, WithVal.algebraMap_right_apply,
    WithVal.ofVal_toVal, IsScalarTower.algebraMap_apply V' E' F₁]

end UnitClosedBallHom

section ProjectiveNormalization

variable {F₁ : Type*} [NormedField F₁] [IsUltrametricDist F₁]

/-- An element of `Subring.unitClosedBall F₁` has zero residue iff its norm in `F₁` is `< 1`. -/
theorem residue_unitClosedBall_eq_zero_iff (x : Subring.unitClosedBall F₁) :
    residue (Subring.unitClosedBall F₁) x = 0 ↔ ‖(x : F₁)‖ < 1 := by
  rw [residue_eq_zero_iff, TauCeti.maximalIdeal_unitClosedBall, TauCeti.mem_unitBallIdeal]

/-- Two elements of `Subring.unitClosedBall F₁` have the same residue iff the norm of their
difference is `< 1`. -/
theorem residue_unitClosedBall_eq_iff (x y : Subring.unitClosedBall F₁) :
    residue (Subring.unitClosedBall F₁) x = residue (Subring.unitClosedBall F₁) y ↔
      ‖(x : F₁) - (y : F₁)‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, residue_unitClosedBall_eq_zero_iff]
  rfl

/-- **Normed reduction of projective coordinates**: given a nonzero vector `v : ι → F₁` over a
finite nonempty index type `ι` in an ultrametric normed field `F₁`, dividing by a coordinate `v i₀`
of maximal norm yields integral coordinates `w : ι → Subring.unitClosedBall F₁` with `w i₀ = 1`
whose reductions are characterized by strict norm inequalities. -/
theorem exists_normalized_unitBall_coords {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : ι → F₁) (hv : ∃ i, v i ≠ 0) :
    ∃ (i₀ : ι) (w : ι → Subring.unitClosedBall F₁),
      v i₀ ≠ 0 ∧
      (∀ j, ‖v j / v i₀‖ ≤ 1) ∧
      (∀ j, (w j : F₁) = v j / v i₀) ∧
      w i₀ = 1 ∧
      IsUnit (w i₀) ∧
      (∀ j, residue (Subring.unitClosedBall F₁) (w j) = 0 ↔ ‖v j‖ < ‖v i₀‖) ∧
      (∀ (m : ℕ) (j k : ι),
        residue (Subring.unitClosedBall F₁) (w j) ^ m =
          residue (Subring.unitClosedBall F₁) (w k) ^ m ↔
          ‖(v j / v i₀) ^ m - (v k / v i₀) ^ m‖ < 1) := by
  obtain ⟨i₀, -, hi₀_max⟩ := Finset.univ.exists_max_image (fun i ↦ ‖v i‖) Finset.univ_nonempty
  have hi₀_ne : v i₀ ≠ 0 := by
    obtain ⟨i, hi⟩ := hv
    exact norm_ne_zero_iff.mp ((norm_pos_iff.mpr hi).trans_le (hi₀_max i (Finset.mem_univ i))).ne'
  have hle : ∀ j, ‖v j / v i₀‖ ≤ 1 := fun j ↦ by
    rw [norm_div]
    exact div_le_one_of_le₀ (hi₀_max j (Finset.mem_univ j)) (norm_nonneg _)
  let w : ι → Subring.unitClosedBall F₁ := fun j ↦
    ⟨v j / v i₀, Subring.mem_unitClosedBall.mpr (hle j)⟩
  have hwi₀ : w i₀ = 1 := Subtype.ext (div_self hi₀_ne)
  refine ⟨i₀, w, hi₀_ne, hle, fun _ ↦ rfl, hwi₀, hwi₀ ▸ isUnit_one, fun j ↦ ?_, fun m j k ↦ ?_⟩
  · rw [residue_unitClosedBall_eq_zero_iff]
    change ‖v j / v i₀‖ < 1 ↔ ‖v j‖ < ‖v i₀‖
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hi₀_ne)]
  · rw [← map_pow, ← map_pow, residue_unitClosedBall_eq_iff]
    simp [w]

end ProjectiveNormalization

section SplittingExtension

/-- Given a characteristic-zero field `E'`, a finite set of polynomials `S : Finset (Polynomial E')`,
a finite family of units `a : Fin k → E'ˣ`, and `0 < M`, there exists a finite field extension
`F₁ : Type` of `E'` over which every `p ∈ S` splits, every `a j` has an `M`-th root in `F₁ˣ`, and
`F₁` contains a primitive `M`-th root of unity. -/
theorem exists_finite_field_ext_roots (E' : Type) [Field E'] [CharZero E']
    (S : Finset (Polynomial E')) {k : ℕ} (a : Fin k → E'ˣ) {M : ℕ} (hM : 0 < M) :
    ∃ (F₁ : Type) (_ : Field F₁) (_ : Algebra E' F₁) (_ : Module.Finite E' F₁),
      (∀ p ∈ S, (p.map (algebraMap E' F₁)).Splits) ∧
      (∀ j : Fin k, ∃ r : F₁ˣ, r ^ M = Units.map (algebraMap E' F₁).toMonoidHom (a j)) ∧
      (∃ ζ : F₁, IsPrimitiveRoot ζ M) := by
  classical
  let S' : Finset (Polynomial E') := S.filter (· ≠ 0)
  let pS : Polynomial E' := ∏ p ∈ S', p
  let pM : Polynomial E' := X ^ M - 1
  let pa : Polynomial E' := ∏ j : Fin k, (X ^ M - C (a j : E'))
  let f : Polynomial E' := pS * pM * pa
  have hpS0 : pS ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp ↦ (Finset.mem_filter.mp hp).2
  have hpM0 : pM ≠ 0 := (monic_X_pow_sub_C (1 : E') hM.ne').ne_zero
  have hpa0 : pa ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ (monic_X_pow_sub_C (a j : E') hM.ne').ne_zero
  have hf0 : f ≠ 0 := mul_ne_zero (mul_ne_zero hpS0 hpM0) hpa0
  let F₁ : Type := f.SplittingField
  have hf_split : (f.map (algebraMap E' F₁)).Splits := SplittingField.splits f
  have hf_map0 : f.map (algebraMap E' F₁) ≠ 0 := map_ne_zero hf0
  refine ⟨F₁, inferInstance, inferInstance, inferInstance, fun p hp ↦ ?_, fun j ↦ ?_, ?_⟩
  · by_cases hp0 : p = 0
    · simp [hp0]
    · have hpS' : p ∈ S' := Finset.mem_filter.mpr ⟨hp, hp0⟩
      have hdvd : p ∣ f := (Finset.dvd_prod_of_mem _ hpS').trans
        ((dvd_mul_right pS pM).trans (dvd_mul_right (pS * pM) pa))
      exact hf_split.of_dvd hf_map0 (Polynomial.map_dvd _ hdvd)
  · have hdvd : X ^ M - C (a j : E') ∣ f :=
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)).trans (dvd_mul_left pa (pS * pM))
    have hsplit : ((X ^ M - C (a j : E')).map (algebraMap E' F₁)).Splits :=
      hf_split.of_dvd hf_map0 (Polynomial.map_dvd _ hdvd)
    have hdeg : ((X ^ M - C (a j : E')).map (algebraMap E' F₁)).degree ≠ 0 := by
      rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, degree_X_pow_sub_C hM]
      exact Nat.cast_ne_zero.mpr hM.ne'
    obtain ⟨r, hr⟩ := Splits.exists_eval_eq_zero hsplit hdeg
    rw [eval_map, eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at hr
    have hr0 : r ≠ 0 := by
      intro hr_zero
      rw [hr_zero, zero_pow hM.ne'] at hr
      exact (a j).ne_zero ((RingHom.injective (algebraMap E' F₁)) (by simpa using hr.symm))
    exact ⟨Units.mk0 r hr0, Units.ext (by simpa using hr)⟩
  · have hdvd : pM ∣ f := (dvd_mul_left pM pS).trans (dvd_mul_right (pS * pM) pa)
    have hsplit_pM : (X ^ M - 1 : F₁[X]).Splits := by
      simpa [pM] using hf_split.of_dvd hf_map0 (Polynomial.map_dvd _ hdvd)
    have hpM_F0 : (X ^ M - 1 : F₁[X]) ≠ 0 := (monic_X_pow_sub_C (1 : F₁) hM.ne').ne_zero
    have hsplit_cyc : (cyclotomic M F₁).Splits :=
      hsplit_pM.of_dvd hpM_F0 (cyclotomic.dvd_X_pow_sub_one M F₁)
    obtain ⟨ζ, hζ⟩ := Splits.exists_eval_eq_zero hsplit_cyc
      (degree_cyclotomic_pos M F₁ hM).ne'
    exact ⟨ζ, (isRoot_cyclotomic_iff_charZero hM).mp hζ⟩

end SplittingExtension

end Lib.AlgebraicGeometry.Degeneration
