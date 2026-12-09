module

public import Lib.HilbertModularForms.Geometry.Classical.X1.XOneNormModel
public import Mathlib.Basic.Complex.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
import Lib.HilbertModularForms.Geometry.Classical.X1.YOneModel
import Mathlib.Tactic.Lemma

/-!
# Base Helpers for Arbitrary Odd `M' ≥ 5`

Provides `CharZero O`, unit casts of odd naturals from `ℤ_[2]`, `IsDomain (yOneBaseRing O N)`,
and the forgetful morphism `yOneForgetLeft : Y₁(5 * M')_B ⟶ Y₁(M')_B` (`P ↦ 5 • P`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory WeierstrassCurve TauCeti
  TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Lib.HilbertModularForms.Geometry.Classical.X1

lemma charZero_of_hom_complex (O : Type) [CommRing O] [IsDomain O]
    (ιK : FractionRing O →+* ℂ) : CharZero O := by
  refine ⟨fun a b h ↦ ?_⟩
  have hC : ((a : ℂ)) = ((b : ℂ)) := by
    have := congrArg (ιK.comp (algebraMap O (FractionRing O))) h
    simpa [map_natCast] using this
  exact Nat.cast_injective hC

lemma isUnit_natCast_of_odd_padicInt (O : Type) [CommRing O] [Algebra ℤ_[2] O]
    {n : ℕ} (hn : Odd n) : IsUnit (n : O) := by
  have hunit2 : IsUnit (n : ℤ_[2]) := by
    have hcop : Nat.Coprime 2 n := Nat.coprime_two_left.mpr hn
    have hab := Nat.gcd_eq_gcd_ab 2 n
    rw [hcop, Nat.cast_one] at hab
    have h2 : ¬ IsUnit (2 : ℤ_[2]) := by
      rw [PadicInt.isUnit_iff]
      have hnorm : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by
        simpa using PadicInt.norm_p (p := 2)
      rw [hnorm]
      norm_num
    by_contra hn_nu
    have h1 : (1 : ℤ_[2]) ∈ IsLocalRing.maximalIdeal ℤ_[2] := by
      have h2m : (2 : ℤ_[2]) ∈ IsLocalRing.maximalIdeal ℤ_[2] :=
        (IsLocalRing.mem_maximalIdeal _).mpr h2
      have hnm : (n : ℤ_[2]) ∈ IsLocalRing.maximalIdeal ℤ_[2] :=
        (IsLocalRing.mem_maximalIdeal _).mpr hn_nu
      have h_eq : (1 : ℤ_[2]) = (2 : ℤ_[2]) * Nat.gcdA 2 n + (n : ℤ_[2]) * Nat.gcdB 2 n := by
        exact_mod_cast hab
      rw [h_eq]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ h2m) (Ideal.mul_mem_right _ _ hnm)
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  simpa using hunit2.map (algebraMap ℤ_[2] O)

lemma isUnit_five_padicInt (O : Type) [CommRing O] [Algebra ℤ_[2] O] : IsUnit (5 : O) :=
  isUnit_natCast_of_odd_padicInt O (by decide)

lemma isDomain_yOneBaseRing_padic (O : Type) [CommRing O] [IsDomain O] [CharZero O]
    [Algebra ℤ_[2] O] {N : ℕ} (hN4 : 4 ≤ N) (hn : Odd N) :
    have : NeZero N := ⟨by omega⟩
    IsDomain (yOneBaseRing O N) := by
  have : NeZero N := ⟨by omega⟩
  have _ : AlgebraicGeometry.IsIntegral (EllObj.yOne (Spec (.of O)) N).base :=
    isIntegral_yOne_domain_charZero O hN4 (isUnit_natCast_of_odd_padicInt O hn)
  exact inferInstance

section ForgetLeft

variable (B : Scheme.{0}) {M' : ℕ} [NeZero M']

lemma neZero_five_mul (M' : ℕ) [NeZero M'] : NeZero (5 * M') := ⟨by have := NeZero.ne M'; omega⟩

lemma isOfNaiveExactOrder_pow_five (_hM'4 : 4 ≤ M') :
    let : NeZero (5 * M') := neZero_five_mul M'
    (EllObj.yOne B (5 * M')).curve.IsOfNaiveExactOrder
      (EllObj.yOnePoint (B := B) (N := 5 * M') ^ 5) M' := by
  let : NeZero (5 * M') := neZero_five_mul M'
  have hord := EllObj.isOfNaiveExactOrder_yOnePoint (B := B) (N := 5 * M')
  rw [EllipticCurveGeom.isOfNaiveExactOrder_iff_forall_lt] at hord ⊢
  refine ⟨?_, fun k hk0 hkM ↦ ?_⟩
  · rw [← pow_mul]; exact hord.1
  · rw [← pow_mul]
    exact hord.2 (5 * k) (by positivity) (by omega)

/-- Forgetful morphism `Y₁(5 * M')_B ⟶ Y₁(M')_B` classifying `5 • P`. -/
def yOneForgetLeftObj (hM'4 : 4 ≤ M') :
    letI := neZero_five_mul M'
    EllObj.yOne B (5 * M') ⟶ EllObj.yOne B M' :=
  letI := neZero_five_mul M'
  Classical.choose (EllObj.existsUnique_hom_yOne hM'4 (isOfNaiveExactOrder_pow_five B hM'4))

/-- Underlying base scheme morphism `(EllObj.yOne B (5 * M')).base ⟶ (EllObj.yOne B M').base`. -/
def yOneForgetLeft (hM'4 : 4 ≤ M') :
    letI := neZero_five_mul M'
    (EllObj.yOne B (5 * M')).base ⟶ (EllObj.yOne B M').base :=
  (yOneForgetLeftObj B hM'4).base

lemma yOneForgetLeftObj_pullback (hM'4 : 4 ≤ M') :
    letI := neZero_five_mul M'
    let k := yOneForgetLeftObj B hM'4
    EllipticCurveGeom.pointsPullback (k ≫ EllObj.yOneι B M').isPullback
      (k ≫ EllObj.yOneι B M').zero_total (EllObj.universalTatePoint B) =
      EllObj.yOnePoint (B := B) (N := 5 * M') ^ 5 :=
  letI := neZero_five_mul M'
  (Classical.choose_spec
    (EllObj.existsUnique_hom_yOne hM'4 (isOfNaiveExactOrder_pow_five B hM'4))).1

lemma pointsPullback_yOneι_eq_yOnePoint {N : ℕ} [NeZero N] (hN : 4 ≤ N)
    {Z : EllObj B} (u : Z ⟶ EllObj.yOne B N) :
    EllipticCurveGeom.pointsPullback u.isPullback u.zero_total EllObj.yOnePoint =
      EllipticCurveGeom.pointsPullback (u ≫ EllObj.yOneι B N).isPullback
        (u ≫ EllObj.yOneι B N).zero_total (EllObj.universalTatePoint B) := by
  let R := ModuliProblem.gammaOneNaiveRepresentableBy (B := B) hN
  have h1 := congrArg (fun α ↦ (ModuliProblem.naiveLevelEquiv Z α).val (.ofAdd 1))
    (R.homEquiv_comp u (𝟙 (EllObj.yOne B N)))
  rw [Category.comp_id, ModuliProblem.naiveLevelEquiv_gammaOneNaiveRepresentableBy_homEquiv,
    ModuliProblem.naiveLevelEquiv_map, MonoidHom.comp_apply,
    ModuliProblem.naiveLevelEquiv_gammaOneNaiveRepresentableBy_homEquiv_id] at h1
  exact h1.symm

lemma residueField_natCast_ne_zero {S : Scheme.{0}} (f : S ⟶ B) {N : ℕ}
    (hres : ∀ b : B, (N : B.residueField b) ≠ 0) (s : S) :
    (N : S.residueField s) ≠ 0 := by
  have h1 : (N : S.residueField s) = (f.residueFieldMap s) (N : B.residueField (f.base s)) := by
    simp
  rw [h1]
  exact fun h0 ↦ hres (f.base s) ((f.residueFieldMap s).hom.injective (h0.trans (map_zero _).symm))

end ForgetLeft

end Lib.HilbertModularForms.Geometry.Classical.X1
