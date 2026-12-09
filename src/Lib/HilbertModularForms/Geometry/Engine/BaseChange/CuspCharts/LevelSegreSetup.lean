module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.LevelThetaQSeries
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.LevelThetaQSeriesConv
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.GlobalCyclotomicSetup
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.AugmentedLevel.AugMinCompact
public import Lib.HilbertModularForms.Geometry.Engine.RMAugNullCuspBase
public import Lib.HilbertModularForms.Geometry.Engine.RMTrueAugNullQSeries
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

/-!
# Segre Embedding and Cyclotomic Setup for Level-`r^i r² n` `q`-Expansion (`M2b`)

Provides the building blocks for `exists_rmAugLevelQExpK`:
1. `RMLevelTorsionQ0Ring` and `rmAugToTorsionQ0`: inclusion `FormalRingQ0 (rmAugQLattice) U_aug R →+*
   FormalRingQ0 (rmLevelTorsionQLattice) U_i R`.
2. `exists_zetaLevelTorsionComplex_in_oGlob`: lifts `zetaLevelTorsionComplex P e n r i` into
   `OGlob M_T M m` whenever `|RMLevelIndex P e (r^i r² n)| ∣ M * m`.
3. `rmAugLevelSegreBundle` & `isProjEmbedding_rmAugLevelSegreBundle`: Segre projective embedding
   of `C_aug ⊆ C × C0`.
4. `exists_tau_augDenom_ne_zero`, `augC0ToFuncFieldAny`, and denominator-clearing helpers
   `clear_denom_eval₂_frac` / `clear_denom_eval₂_field`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits NumberField Over
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open New New.LineBundle
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts

section LevelSegreSetup

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Shorthand for the level-`r^i r² n` formal `q`-expansion ring `FormalRingQ0 M_i U_i O`. -/
abbrev RMLevelTorsionQ0Ring (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (i : ℕ)
    (O : Type*) [CommRing O] : Type _ :=
  FormalRingQ0 (rmLevelTorsionQLattice P he hn hr i)
    (rmLevelTorsionUnitSubgroup P e n r i)
    (rmLevelTorsionUnitSubgroup_le_totPos P e n r i) O

/-- Inclusion `FormalRingQ0 (rmAugQLattice) U_aug R →+* RMLevelTorsionQ0Ring ... R`. -/
def rmAugToTorsionQ0 (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (i : ℕ)
    (R : Type*) [CommRing R] :
    FormalRingQ0 (rmAugQLattice P he hn hr) (rmAugCuspUnitSubgroup P e n r)
        (rmAugCuspUnitSubgroup_le_totPos P e n r) R →+*
      RMLevelTorsionQ0Ring P he hn hr i R where
  toFun f :=
    let g := formalRingQ0OfLe (rmAugQLattice_le_rmLevelTorsionQLattice P he hn hr i)
      (rmAugCuspUnitSubgroup P e n r) (rmAugCuspUnitSubgroup_le_totPos P e n r) R f
    ⟨g.1, fun u ↦ g.2 ⟨u.1, rmLevelTorsionUnitSubgroup_le_aug P he hn hr i u.2⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

/-- Unit `ζ₁ ∈ OGlob M_T M m` lifting `zetaLevelTorsionComplex P e n r i` whenever `M₁ ∣ M * m`. -/
theorem exists_zetaLevelTorsionComplex_in_oGlob (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (i : ℕ)
    (M m : ℕ) [NeZero M] [NeZero m] [Finite (RMLevelIndex P e (r * r * n))]
    (hdvd : Nat.card (RMLevelIndex P e (r ^ i * (r * r * n))) ∣ M * m) :
    let M_T := Nat.card (RMLevelIndex P e (r * r * n))
    let D := M_T * M * m
    have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero Nat.card_pos.ne' (NeZero.ne M)) (NeZero.ne m)
    ∃ ζ₁ : (OGlob M_T M m)ˣ,
      cycAwayComplexHom (M * m) D hD ζ₁ = (zetaLevelTorsionComplex P e n r i : ℂ) := by
  intro M_T D hD
  have _ : NeZero (M * m) := ⟨mul_ne_zero (NeZero.ne M) (NeZero.ne m)⟩
  have hN₁0 : r ^ i * (r * r * n) ≠ 0 :=
    mul_ne_zero (pow_ne_zero i hr.pos.ne') (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
  have _ : Finite (RMLevelIndex P e (r ^ i * (r * r * n))) := finite_rmLevelIndex P he hN₁0
  let M₁ := Nat.card (RMLevelIndex P e (r ^ i * (r * r * n)))
  have _ : NeZero D := ⟨hD⟩
  let K := CyclotomicField (M * m) ℚ
  have _ : NeZero ((M * m : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne (M * m))⟩
  have _ : IsCyclotomicExtension {M * m} ℚ K := CyclotomicField.isCyclotomicExtension (M * m) ℚ
  obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot ℚ K
    (Set.mem_singleton (M * m)) (NeZero.ne (M * m))
  have hζ_int : IsIntegral ℤ ζ :=
    ⟨Polynomial.X ^ (M * m) - 1, Polynomial.monic_X_pow_sub_C _ (NeZero.ne (M * m)), by
      simp [hζ.pow_eq_one]⟩
  let ζint : 𝓞 K := ⟨ζ, hζ_int⟩
  have hζint_pow : ζint ^ (M * m) = 1 :=
    Subtype.ext ((map_pow (algebraMap (𝓞 K) K) ζint (M * m)).trans hζ.pow_eq_one)
  let ζu : (𝓞 K)ˣ :=
    ⟨ζint, ζint ^ (M * m - 1),
      by rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne (M * m))), hζint_pow],
      by rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne (M * m))), hζint_pow]⟩
  let ιL := cyclotomicComplexAlgHom (M * m)
  have hζC : IsPrimitiveRoot (ιL ((ζu : 𝓞 K) : K)) (M * m) :=
    hζ.map_of_injective ιL.toRingHom.injective
  have hpow1 : (zetaLevelTorsionComplex P e n r i : ℂ) ^ M₁ = 1 := by
    dsimp only [zetaLevelTorsionComplex, M₁]
    rw [Units.val_mk0, ← Complex.exp_natCast_mul]
    have hM₁0 : (Nat.card (RMLevelIndex P e (r ^ i * (r * r * n))) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    rw [mul_div_cancel₀ _ hM₁0, Complex.exp_two_pi_mul_I]
  obtain ⟨q, hq⟩ := hdvd
  have hpowMm : (zetaLevelTorsionComplex P e n r i : ℂ) ^ (M * m) = 1 := by
    rw [hq, pow_mul, hpow1, one_pow]
  obtain ⟨a, -, ha⟩ := hζC.eq_pow_of_pow_eq_one hpowMm
  let alg : 𝓞 K →+* OGlob M_T M m := algebraMap _ _
  refine ⟨Units.map alg.toMonoidHom (ζu ^ a), ?_⟩
  change cycAwayComplexHom (M * m) D hD (alg ((ζu ^ a : (𝓞 K)ˣ) : 𝓞 K)) = _
  rw [cycAwayComplexHom, RingHom.comp_apply,
    show (alg _ : CycAway (M * m) D) = algebraMap (𝓞 K) (CycAway (M * m) D) _ from rfl,
    awayLift_algebraMap (m := M * m) D hD]
  push_cast; rw [map_pow]; exact ha

/-- Index type for the Segre embedding of `C_aug ⊆ C × C0`. -/
abbrev RMAugLevelSegreIdx (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r i : ℕ) : Bool → Type
  | false => RMLevelIndex P e (r ^ i * (r * r * n)) → RMLevelIndex P e (r * r * n)
  | true => RMLevelIndex P e (r * r * n) ⊕ Unit

/-- Target line bundles on the two factors of `rmAugLevelTarget C C0`. -/
def rmAugLevelSegreTargetBundle {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    (C : RMLevelClosure P he hn hr hr1 i ιO) (C0 : RMAugNullClosure P he hn hr hr1 ιO) :
    (b : Bool) → LineBundle (rmAugLevelTarget C C0 b).left (RMAugLevelSegreIdx P e n r i b)
  | false => LineBundle.pi (levelCoordBundle C)
  | true => rmAugC0Bundle C0

/-- Segre line bundle on `C_aug.scheme.left` combining `LineBundle.pi (levelCoordBundle C)` and
`rmAugC0Bundle C0`. -/
def rmAugLevelSegreBundle {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (C_aug : RMAugLevelClosure C C0) :
    LineBundle C_aug.scheme.left ((b : Bool) → RMAugLevelSegreIdx P e n r i b) :=
  LineBundle.pi fun b ↦ (rmAugLevelSegreTargetBundle C C0 b).pull (C_aug.proj b).left

theorem isProjEmbedding_rmAugLevelSegreBundle {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (C_aug : RMAugLevelClosure C C0) :
    (rmAugLevelSegreBundle C_aug).IsProjEmbedding C_aug.scheme.hom := by
  have _ : IsProper C_aug.scheme.hom := isProper_rmAugLevelClosure C_aug
  have hN : ∀ b : Bool,
      (rmAugLevelSegreTargetBundle C C0 b).IsProjEmbedding (rmAugLevelTarget C C0 b).hom
    | false => isProjEmbedding_pi_rmLevelCoordBundle P he hn hr hr1 i ιO C
    | true => isProjEmbedding_rmAugC0Bundle C0
  exact isProjEmbedding_pi C_aug.proj hN C_aug.hom_ext

theorem exists_tau_augDenom_ne_zero (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) :
    ∃ τ : HilbertHalfSpace F, rmAugNullCoords P e n r τ (Sum.inl 0) ≠ 0 := by
  by_contra! hall
  have h0 : rmAugNullDenomQSeries P he hn hr (zetaLevelComplex P e n r) = 0 :=
    formalQSeries_eq_zero_of_isConvergentQSeries_zero
      (by simpa only [show (fun τ ↦ rmAugNullCoords P e n r τ (Sum.inl 0)) = 0 from funext hall]
          using isConvergentQSeries_rmAugNullDenom P he hn hr)
  have h1 : (rmAugNullDenomQSeries P he hn hr (zetaLevelComplex P e n r)).coeff
      (PosSupport.zero (rmAugQLattice P he hn hr)) = 1 := by
    change FormalQSeries.constCoeffHom
      (rmThetaQLatticeToAug P he hn hr ℂ (rmLevelThetaNullQSeries P he hn hr 0
        (zetaLevelComplex P e n r)) ^ (4 * 2 ^ Module.finrank ℚ F)) = 1
    rw [map_pow]
    change (rmThetaQLatticeToAug P he hn hr ℂ
      (rmLevelThetaNullQSeries P he hn hr 0 (zetaLevelComplex P e n r))).coeff
      (PosSupport.zero _) ^ _ = 1
    rw [rmThetaQLatticeToAug_constCoeff, rmLevelThetaNullQSeries_constCoeff_zero, one_pow]
  rw [h0] at h1
  exact one_ne_zero h1.symm

/-- Canonical generic-point homomorphism `Γ(C0, V₀) →+* K(C_aug)` (no DVR assumption on `O`). -/
def augC0ToFuncFieldAny {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsNoetherianRing O] {ιO : O →+* ℂ}
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0) :
    let _ : AlgebraicGeometry.IsIntegral C_aug.scheme.left := isIntegral_rmAugLevelClosure X C_aug
    Γ(C0.scheme.left, (rmAugC0Bundle C0).opens (Sum.inl 0)) →+* C_aug.scheme.left.functionField := by
  intro _
  let V₀ := (rmAugC0Bundle C0).opens (Sum.inl 0)
  have hne : Nonempty ((rmAugProjNull C_aug).left ⁻¹ᵁ V₀) := by
    obtain ⟨τ₁, hτ₁⟩ := exists_tau_augDenom_ne_zero P he hn hr
    have hcoords : (rmAugC0Bundle C0).IsHomogeneousCoords (C0.point τ₁).left
        (rmAugNullCoords P e n r τ₁) := by
      dsimp only [rmAugC0Bundle]
      rw [IsHomogeneousCoords.pull_iff, ← Over.comp_left, C0.point_comp_proj]
      exact rmAugNullCoordPoint_isHomogeneousCoords P he hn hr hr1 ιO τ₁
    have hlands := (hcoords.landsIn_iff_isUnit (Sum.inl 0)).mpr hτ₁.isUnit
    have hpt : (rmAugProjNull C_aug).left ((C_aug.point τ₁).left (IsLocalRing.closedPoint ℂ)) ∈ V₀ := by
      have hcomp := congrArg (fun m ↦ m.left (IsLocalRing.closedPoint ℂ))
        (rmAugProjNull_comp_point C_aug τ₁)
      change (rmAugProjNull C_aug).left ((C_aug.point τ₁).left (IsLocalRing.closedPoint ℂ)) =
        (C0.point τ₁).left (IsLocalRing.closedPoint ℂ) at hcomp
      rw [hcomp]
      exact hlands trivial
    exact ⟨⟨(C_aug.point τ₁).left (IsLocalRing.closedPoint ℂ), hpt⟩⟩
  exact (C_aug.scheme.left.germToFunctionField ((rmAugProjNull C_aug).left ⁻¹ᵁ V₀)).hom.comp
    ((rmAugProjNull C_aug).left.app V₀).hom

/-- Clearing denominators in `MvPolynomial.eval₂` over a field `K`. -/
theorem clear_denom_eval₂_field {σ O K : Type*} [CommRing O] [Field K]
    (φ : O →+* K) (num : σ → K) (den : K) (hden : den ≠ 0) (P : MvPolynomial σ O) :
    den ^ P.totalDegree * MvPolynomial.eval₂ φ (fun j ↦ num j / den) P =
      ∑ s ∈ P.support, φ (P.coeff s) *
        den ^ (P.totalDegree - s.sum fun _ k ↦ k) * ∏ j ∈ s.support, num j ^ s j := by
  rw [MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hpow : den ^ P.totalDegree =
      den ^ (P.totalDegree - s.sum fun _ k ↦ k) * ∏ j ∈ s.support, den ^ s j := by
    rw [Finset.prod_pow_eq_pow_sum, ← pow_add]
    congr 1; exact (Nat.sub_add_cancel (MvPolynomial.le_totalDegree hs)).symm
  have hcancel : (∏ j ∈ s.support, den ^ s j) * ∏ j ∈ s.support, (num j / den) ^ s j =
      ∏ j ∈ s.support, num j ^ s j := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← mul_pow, mul_div_cancel₀ _ hden]
  calc den ^ P.totalDegree * (φ (P.coeff s) * ∏ j ∈ s.support, (num j / den) ^ s j)
      = φ (P.coeff s) * den ^ (P.totalDegree - s.sum fun _ k ↦ k) *
          ((∏ j ∈ s.support, den ^ s j) * ∏ j ∈ s.support, (num j / den) ^ s j) := by
            rw [hpow]; ring
    _ = _ := by rw [hcancel]

/-- Clearing denominators in `MvPolynomial.eval₂` inside `FractionRing R`. -/
theorem clear_denom_eval₂_frac {σ O R : Type*} [CommRing O] [CommRing R] [IsDomain R]
    (φ : O →+* R) (num : σ → R) (den : R) (hden : den ≠ 0) (P : MvPolynomial σ O) :
    let K := FractionRing R
    (algebraMap R K den) ^ P.totalDegree *
      MvPolynomial.eval₂ ((algebraMap R K).comp φ)
        (fun j ↦ algebraMap R K (num j) / algebraMap R K den) P =
      algebraMap R K (∑ s ∈ P.support, φ (P.coeff s) *
        den ^ (P.totalDegree - s.sum fun _ k ↦ k) * ∏ j ∈ s.support, num j ^ s j) := by
  intro K
  have hdK : algebraMap R K den ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hden
  rw [clear_denom_eval₂_field ((algebraMap R K).comp φ) (fun j ↦ algebraMap R K (num j))
    (algebraMap R K den) hdK P, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [RingHom.comp_apply, map_mul, map_pow, map_prod]

theorem rmAugNullNumQSeries_mem_formalRingQ0 {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ}
    {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    {O : Type} [CommRing O] {ζ_T : Oˣ}
    (hζT_pow : ζ_T ^ Nat.card (RMLevelIndex P e (r * r * n)) = 1)
    (j : RMLevelIndex P e (r * r * n) ⊕ Unit) :
    rmAugNullNumQSeries P he hn hr j ζ_T ∈
      FormalRingQ0 (rmAugQLattice P he hn hr) (rmAugCuspUnitSubgroup P e n r)
        (rmAugCuspUnitSubgroup_le_totPos P e n r) O := by
  rcases j with s | ⟨⟩
  · exact Subring.pow_mem _ (by
      have hm := rmLevelThetaNullQSeries_mem_formalRingQ0 P he hn hr s hζT_pow
      exact (formalRingQ0OfLe (rmThetaQLattice_le_rmAugQLattice P he hn hr)
        (rmAugCuspUnitSubgroup P e n r) (rmAugCuspUnitSubgroup_le_totPos P e n r) O
        ⟨_, hm⟩).2) _
  · classical
    let _ := @Fintype.ofFinite _ (finite_rmTwoTorsionIndex P)
    let S := FormalRingQ0 (rmAugQLattice P he hn hr) (rmAugCuspUnitSubgroup P e n r)
      (rmAugCuspUnitSubgroup_le_totPos P e n r) O
    let p : Polynomial S := ∏ δ : RMTwoTorsionIndex P,
      (Polynomial.X - Polynomial.C ⟨_, rmTwoTorsionTheta4QSeries_mem_formalRingQ0 P he hn hr δ O⟩)
    have hmem : S.subtype (p.coeff (2 ^ (2 * Module.finrank ℚ F) - 2 ^ Module.finrank ℚ F)) ∈ S :=
      (p.coeff _).2
    rw [← Polynomial.coeff_map S.subtype] at hmem
    convert hmem using 1
    simp [p, Polynomial.map_prod, rmAugNullNumQSeries, rmAugE0QSeries]

theorem isConvergentQSeries_formalQSeriesOfLe {M₁ M₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hle : (M₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ (M₂ : FractionalIdeal (𝓞 F)⁰ F))
    {f : FormalQSeries F M₁ ℂ} {g : HilbertHalfSpace F → ℂ}
    (hf : IsConvergentQSeries f g) :
    IsConvergentQSeries (formalQSeriesOfLe hle ℂ f) g := fun τ ↦ by
  let ι : PosSupport M₁ → PosSupport M₂ := fun ν ↦ ⟨ν.1, hle ν.2.1, ν.2.2⟩
  have hι : Function.Injective ι := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  refine ⟨(hι.summable_iff (f := fun ν ↦ ‖(formalQSeriesOfLe hle ℂ f).coeff ν * eF ν.1 τ‖)
      fun ν hν ↦ by simp [formalQSeriesOfLe, show ν.1 ∉ _ from fun h ↦ hν ⟨⟨ν.1, h, ν.2.2⟩, rfl⟩]).mp
        ((hf τ).1.congr fun ν ↦ by simp [formalQSeriesOfLe, ι, ν.2.1]),
    (hι.hasSum_iff fun ν hν ↦ by
        simp [formalQSeriesOfLe, show ν.1 ∉ _ from fun h ↦ hν ⟨⟨ν.1, h, ν.2.2⟩, rfl⟩]).mp
      ((hf τ).2.congr_fun fun ν ↦ by simp [formalQSeriesOfLe, ι, ν.2.1])⟩

theorem hasSum_zero_formalQSeries {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (τ : HilbertHalfSpace F) :
    HasSum (fun ν : PosSupport M ↦ (0 : FormalQSeries F M ℂ).coeff ν * eF ν.1 τ) 0 := by
  have : (fun ν : PosSupport M ↦ (0 : FormalQSeries F M ℂ).coeff ν * eF ν.1 τ) = 0 :=
    funext fun _ ↦ zero_mul _
  rw [this]; exact hasSum_zero

/-- Constant-term ring homomorphism `R →+* FormalRingQ0 M U hU R`. -/
def formalRingQ0ConstRingHom (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (U : Subgroup (𝓞 F)ˣ)
    (hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F))
    (R : Type*) [CommRing R] : R →+* FormalRingQ0 M U hU R where
  toFun := formalRingQ0Const M U hU
  map_one' := Subtype.ext (map_one FormalQSeries.constHom)
  map_zero' := Subtype.ext (map_zero FormalQSeries.constHom)
  map_add' _ _ := Subtype.ext (map_add FormalQSeries.constHom _ _)
  map_mul' _ _ := Subtype.ext (map_mul FormalQSeries.constHom _ _)

theorem polyHom_eval_val {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {U : Subgroup (𝓞 F)ˣ}
    {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {O σ : Type} [CommRing O] (num : σ → FormalRingQ0 M U hU O) (b₀ : σ)
    (P_pol : MvPolynomial σ O) :
    ((∑ s ∈ P_pol.support, formalRingQ0ConstRingHom M U hU O (P_pol.coeff s) *
        (num b₀) ^ (P_pol.totalDegree - s.sum fun _ k ↦ k) *
        ∏ α ∈ s.support, num α ^ s α : FormalRingQ0 M U hU O) : FormalQSeries F M O) =
      ∑ s ∈ P_pol.support, FormalQSeries.constHom (P_pol.coeff s) *
        (num b₀).1 ^ (P_pol.totalDegree - s.sum fun _ k ↦ k) *
        ∏ α ∈ s.support, (num α).1 ^ s α := by
  change (FormalRingQ0 M U hU O).subtype _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_mul, map_mul, map_pow, map_prod]
  simp only [Subring.coe_subtype, map_pow]; rfl

end LevelSegreSetup

end Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
