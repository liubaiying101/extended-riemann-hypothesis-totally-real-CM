module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesBridge
public import Lib.HilbertModularForms.Silliman.DegreeOne.LOneKModularBridge
public import TauCeti.AlgebraicGeometry.Normalization.ProjectiveLine
public import TauCeti.NumberTheory.ModularForms.DiamondOperators
import Lib.HilbertModularForms.Silliman.DegreeOne.ModPCuspSep
import Lib.HilbertModularForms.Silliman.DegreeOne.NormCurveFin
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring

/-!
# `LOneK` Ratio Cocycle, Diamond Compatibility, and `root12Submodule` (`g = 1`)

Constructs:
1. `mfRatio_mul_mfRatio`, `mfRatio_self`, `gamma0Map_lift_diagSL`.
2. `gActionLOneK_mfRatio_diamondOp`, `gActionLOneK_mfPow12DivDelta_diamondOp`,
   `gActionLOneK_mfPow12DivE4_diamondOp`, `diamondOp_ne_zero`.
3. `isIntegrallyClosed_overlapChart`, `isFractionRing_overlapChart`, and `root12Submodule`
   with `moduleFinite_root12Submodule` and `isLocalizedModule_root12Submodule`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CongruenceSubgroup Matrix.SpecialLinearGroup
  NumberField Subgroup.CompactifiedQuotient TauCeti TauCeti.AlgebraicGeometry
  TauCeti.ModularForm TauCeti.RiemannSurface UpperHalfPlane
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped IntermediateField Matrix MatrixGroups ModularForm nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section RatioAndDiamond

private lemma ext_ofQuotient_gOne {N : ℕ}
    {F G : MeromorphicFunction ((CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient}
    (h : ∀ τ : ℍ, F (ofQuotient (Quotient.mk _ τ)) = G (ofQuotient (Quotient.mk _ τ))) :
    F = G :=
  DFunLike.coe_injective <| F.continuous.ext_on Subgroup.CompactifiedQuotient.dense_range_ofQuotient
    G.continuous (by
      rintro _ ⟨p, rfl⟩
      induction p using Quotient.inductionOn with | h τ => exact h τ)

theorem mfRatio_mul_mfRatio {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N)
    (w : ℕ) (f₁ f₂ f₃ : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) (w : ℤ))
    (hf₁_q : ∀ n : ℕ, (qExpansion 1 f₁).coeff n ∈ Subfield.closure {z : ℂ | z ^ m = 1})
    (hf₂_q : ∀ n : ℕ, (qExpansion 1 f₂).coeff n ∈ Subfield.closure {z : ℂ | z ^ m = 1})
    (hf₃_q : ∀ n : ℕ, (qExpansion 1 f₃).coeff n ∈ Subfield.closure {z : ℂ | z ^ m = 1})
    (hf₂0 : f₂ ≠ 0) (hf₃0 : f₃ ≠ 0) :
    mfRatio hmN w f₁ f₂ hf₁_q hf₂_q * mfRatio hmN w f₂ f₃ hf₂_q hf₃_q =
      mfRatio hmN w f₁ f₃ hf₁_q hf₃_q := by
  have hb2 := mfPow12DivDelta_ne_zero hmN w f₂ hf₂_q hf₂0
  have hb3 := mfPow12DivDelta_ne_zero hmN w f₃ hf₃_q hf₃0
  let A₁₂ := mfWeight12DivDelta hmN w
    (_root_.ModularForm.mcast (by push_cast; ring) (f₁.mul (f₂.pow 11)))
    (mul_pow_eleven_qExpansion_mem f₁ f₂ hf₁_q hf₂_q)
  let A₂₃ := mfWeight12DivDelta hmN w
    (_root_.ModularForm.mcast (by push_cast; ring) (f₂.mul (f₃.pow 11)))
    (mul_pow_eleven_qExpansion_mem f₂ f₃ hf₂_q hf₃_q)
  let A₁₃ := mfWeight12DivDelta hmN w
    (_root_.ModularForm.mcast (by push_cast; ring) (f₁.mul (f₃.pow 11)))
    (mul_pow_eleven_qExpansion_mem f₁ f₃ hf₁_q hf₃_q)
  let B₂ := mfPow12DivDelta hmN w f₂ hf₂_q
  have hcross : A₁₂ * A₂₃ = A₁₃ * B₂ := by
    apply Subtype.ext; apply Subtype.ext; apply ext_ofQuotient_gOne; intro τ
    have hA12 : (A₁₂.1.1 : MeromorphicFunction _) (ofQuotient (Quotient.mk _ τ)) =
        ((f₁ τ * f₂ τ ^ 11) * (_root_.ModularForm.discriminant τ) ^ (-(w : ℤ)) : ℂ) := by
      change (mfWeight12DivDelta hmN w _ _).1.1 (ofQuotient (Quotient.mk _ τ)) = _
      rw [coe_mfWeight12DivDelta, IsWeakForm.meromorphicFunction_ofQuotient_mk]; rfl
    have hA23 : (A₂₃.1.1 : MeromorphicFunction _) (ofQuotient (Quotient.mk _ τ)) =
        ((f₂ τ * f₃ τ ^ 11) * (_root_.ModularForm.discriminant τ) ^ (-(w : ℤ)) : ℂ) := by
      change (mfWeight12DivDelta hmN w _ _).1.1 (ofQuotient (Quotient.mk _ τ)) = _
      rw [coe_mfWeight12DivDelta, IsWeakForm.meromorphicFunction_ofQuotient_mk]; rfl
    have hA13 : (A₁₃.1.1 : MeromorphicFunction _) (ofQuotient (Quotient.mk _ τ)) =
        ((f₁ τ * f₃ τ ^ 11) * (_root_.ModularForm.discriminant τ) ^ (-(w : ℤ)) : ℂ) := by
      change (mfWeight12DivDelta hmN w _ _).1.1 (ofQuotient (Quotient.mk _ τ)) = _
      rw [coe_mfWeight12DivDelta, IsWeakForm.meromorphicFunction_ofQuotient_mk]; rfl
    have hB2 : (B₂.1.1 : MeromorphicFunction _) (ofQuotient (Quotient.mk _ τ)) =
        (f₂ τ ^ 12 * (_root_.ModularForm.discriminant τ) ^ (-(w : ℤ)) : ℂ) := by
      change (mfPow12DivDelta hmN w f₂ hf₂_q).1.1 (ofQuotient (Quotient.mk _ τ)) = _
      rw [coe_mfPow12DivDelta, IsWeakForm.meromorphicFunction_ofQuotient_mk]
      simp only [Pi.mul_apply, _root_.ModularForm.coe_mcast]; rfl
    change ((A₁₂.1.1 : MeromorphicFunction _) * (A₂₃.1.1 : MeromorphicFunction _))
        (ofQuotient (Quotient.mk _ τ)) =
      ((A₁₃.1.1 : MeromorphicFunction _) * (B₂.1.1 : MeromorphicFunction _))
        (ofQuotient (Quotient.mk _ τ))
    rw [MeromorphicFunction.mul_apply_of_eq_coe hA12 hA23,
      MeromorphicFunction.mul_apply_of_eq_coe hA13 hB2]
    congr 1; ring
  change (A₁₂ / B₂) * (A₂₃ / mfPow12DivDelta hmN w f₃ hf₃_q) =
    A₁₃ / mfPow12DivDelta hmN w f₃ hf₃_q
  rw [div_mul_div_comm, hcross, div_eq_div_iff (mul_ne_zero hb2 hb3) hb3]
  ring

theorem mfRatio_self {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N)
    (w : ℕ) (f : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) (w : ℤ))
    (hf_q : ∀ n : ℕ, (qExpansion 1 f).coeff n ∈ Subfield.closure {z : ℂ | z ^ m = 1})
    (hf0 : f ≠ 0) :
    mfRatio hmN w f f hf_q hf_q = 1 := by
  have hnum : mfWeight12DivDelta hmN w
      (_root_.ModularForm.mcast (by push_cast; ring) (f.mul (f.pow 11)))
      (mul_pow_eleven_qExpansion_mem f f hf_q hf_q) = mfPow12DivDelta hmN w f hf_q := by
    apply Subtype.ext; apply Subtype.ext; apply ext_ofQuotient_gOne; intro τ
    rw [coe_mfWeight12DivDelta, coe_mfPow12DivDelta, IsWeakForm.meromorphicFunction_ofQuotient_mk,
      IsWeakForm.meromorphicFunction_ofQuotient_mk]
    simp only [Pi.mul_apply, _root_.ModularForm.coe_mcast, _root_.ModularForm.coe_mul,
      _root_.ModularForm.coe_pow, Pi.pow_apply]
    congr 1; ring_nf
  rw [mfRatio, hnum]
  exact div_self (mfPow12DivDelta_ne_zero hmN w f hf_q hf0)

theorem gamma0Map_lift_diagSL {N : ℕ} [NeZero N] (a : (ZMod N)ˣ) {γ : SL(2, ℤ)}
    (hγ : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ = diagSL N a) :
    ∃ hγ0 : γ ∈ Gamma0 N, (Gamma0Map N).toHomUnits ⟨γ, hγ0⟩ = a := by
  have h10 : ((γ 1 0 : ℤ) : ZMod N) = 0 := by
    have h := congrArg (fun M : SL(2, ZMod N) ↦ M 1 0) hγ
    simpa [diagSL] using h
  have hγ0 : γ ∈ Gamma0 N := by rw [Gamma0_mem]; exact h10
  refine ⟨hγ0, Units.ext ?_⟩
  have h11 : ((γ 1 1 : ℤ) : ZMod N) = (a : ZMod N) := by
    have h := congrArg (fun M : SL(2, ZMod N) ↦ M 1 1) hγ
    simpa [diagSL] using h
  exact h11

theorem gActionLOneK_mfRatio_diamondOp {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N)
    (w : ℕ) (f₁ f₂ : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) (w : ℤ))
    (hf₁_q : ∀ n : ℕ, (qExpansion 1 f₁).coeff n ∈ Subfield.closure {z : ℂ | z ^ m = 1})
    (hf₂_q : ∀ n : ℕ, (qExpansion 1 f₂).coeff n ∈ Subfield.closure {z : ℂ | z ^ m = 1})
    (a : (ZMod N)ˣ)
    (hfa₁_q : ∀ n : ℕ, (qExpansion 1 (diamondOp (w : ℤ) a f₁)).coeff n ∈
      Subfield.closure {z : ℂ | z ^ m = 1})
    (hfa₂_q : ∀ n : ℕ, (qExpansion 1 (diamondOp (w : ℤ) a f₂)).coeff n ∈
      Subfield.closure {z : ℂ | z ^ m = 1}) :
    gActionLOneK hmN a (mfRatio hmN w f₁ f₂ hf₁_q hf₂_q) =
      mfRatio hmN w (diamondOp (w : ℤ) a f₁) (diamondOp (w : ℤ) a f₂) hfa₁_q hfa₂_q := by
  obtain ⟨γ, hγ⟩ := exists_sl2z_lift_diagSL N a
  obtain ⟨hγ0, hγu⟩ := gamma0Map_lift_diagSL a hγ
  exact gActionLOneK_mfRatio hmN w f₁ f₂ _ _ hf₁_q hf₂_q hfa₁_q hfa₂_q a γ hγ
    (coe_diamondOp (w : ℤ) a ⟨γ, hγ0⟩ hγu f₁) (coe_diamondOp (w : ℤ) a ⟨γ, hγ0⟩ hγu f₂)

theorem gActionLOneK_mfPow12DivDelta_diamondOp {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N)
    (w : ℕ) (f : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) (w : ℤ))
    (hf_q : ∀ n : ℕ, (qExpansion 1 f).coeff n ∈ Subfield.closure {z : ℂ | z ^ m = 1})
    (a : (ZMod N)ˣ)
    (hfa_q : ∀ n : ℕ, (qExpansion 1 (diamondOp (w : ℤ) a f)).coeff n ∈
      Subfield.closure {z : ℂ | z ^ m = 1}) :
    gActionLOneK hmN a (mfPow12DivDelta hmN w f hf_q) =
      mfPow12DivDelta hmN w (diamondOp (w : ℤ) a f) hfa_q := by
  obtain ⟨γ, hγ⟩ := exists_sl2z_lift_diagSL N a
  obtain ⟨hγ0, hγu⟩ := gamma0Map_lift_diagSL a hγ
  have hw12 : (12 : ℕ) • (w : ℤ) = ((12 * w : ℕ) : ℤ) := by rw [nsmul_eq_mul]; push_cast; ring
  have hsl : (⇑(_root_.ModularForm.mcast hw12 ((diamondOp (w : ℤ) a f).pow 12)) : ℍ → ℂ) =
      ((⇑(_root_.ModularForm.mcast hw12 (f.pow 12)) : ℍ → ℂ) ∣[((12 * w : ℕ) : ℤ)]
        mapGL ℝ γ) := by
    have hf_sl : ⇑(diamondOp (w : ℤ) a f) = ⇑f ∣[(w : ℤ)] mapGL ℝ γ :=
      coe_diamondOp (w : ℤ) a ⟨γ, hγ0⟩ hγu f
    have hpow : ∀ (k : ℕ) (g : ℍ → ℂ),
        (g ^ k) ∣[((k * w : ℕ) : ℤ)] mapGL ℝ γ = (g ∣[(w : ℤ)] mapGL ℝ γ) ^ k := fun k g ↦ by
      induction k with
      | zero => ext τ; simp [_root_.ModularForm.slash_apply]
      | succ k ih =>
        have hw : ((k * w : ℕ) : ℤ) + (w : ℤ) = (((k + 1) * w : ℕ) : ℤ) := by push_cast; ring
        have hm := _root_.ModularForm.mul_slash ((k * w : ℕ) : ℤ) (w : ℤ) (mapGL ℝ γ) (g ^ k) g
        have hdet : |(Matrix.GeneralLinearGroup.det (mapGL ℝ γ) : ℝ)| = 1 := by
          have hd : (Matrix.GeneralLinearGroup.det (mapGL ℝ γ) : ℝ) = 1 :=
            Matrix.SpecialLinearGroup.det_coe _
          rw [hd, abs_one]
        rw [hw, hdet, one_smul] at hm
        rw [pow_succ, pow_succ, hm, ih]
    change (⇑(diamondOp (w : ℤ) a f) : ℍ → ℂ) ^ 12 = _
    rw [hf_sl, ← hpow 12 ⇑f]; rfl
  exact gActionLOneK_mfWeight12DivDelta hmN w
    (_root_.ModularForm.mcast hw12 (f.pow 12))
    (_root_.ModularForm.mcast hw12 ((diamondOp (w : ℤ) a f).pow 12))
    (pow_qExpansion_mem_subfield 12 f hf_q)
    (pow_qExpansion_mem_subfield 12 (diamondOp (w : ℤ) a f) hfa_q) a γ hγ hsl

theorem gActionLOneK_mfPow12DivE4_diamondOp {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N)
    (w : ℕ) (f : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) (w : ℤ))
    (hf_q : ∀ n : ℕ, (qExpansion 1 f).coeff n ∈ Subfield.closure {z : ℂ | z ^ m = 1})
    (a : (ZMod N)ˣ)
    (hfa_q : ∀ n : ℕ, (qExpansion 1 (diamondOp (w : ℤ) a f)).coeff n ∈
      Subfield.closure {z : ℂ | z ^ m = 1}) :
    gActionLOneK hmN a (mfPow12DivE4 hmN w f hf_q) =
      mfPow12DivE4 hmN w (diamondOp (w : ℤ) a f) hfa_q := by
  rw [mfPow12DivE4, mfPow12DivE4, map_div₀, gActionLOneK_mfPow12DivDelta_diamondOp,
    map_pow, show (jUnit hmN : LOneK N m hmN) = jLOneK hmN from rfl, gActionLOneK_jLOneK]

theorem diamondOp_ne_zero {N : ℕ} [NeZero N] {k : ℤ} (a : (ZMod N)ˣ)
    {f : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ≠ 0) :
    diamondOp k a f ≠ 0 := fun h0 ↦ by
  have h1 : f = diamondOp k a⁻¹ (diamondOp k a f) := by
    rw [← LinearMap.comp_apply, ← diamondOp_mul, inv_mul_cancel, diamondOp_one, LinearMap.id_apply]
  rw [h0, map_zero] at h1
  exact hf h1

end RatioAndDiamond

section Root12Submodule

theorem isIntegrallyClosed_overlapChart {R K : Type} [CommRing R] [Field K] [Algebra R K]
    (u : Kˣ) [IsFractionRing (projectiveLineNormalization.overlapChart R u) K] :
    IsIntegrallyClosed (projectiveLineNormalization.overlapChart R u) :=
  (isIntegrallyClosed_iff_isIntegrallyClosedIn K).mpr inferInstance

theorem isFractionRing_overlapChart {p : ℕ} [Fact p.Prime] {m : ℕ} [NeZero m]
    {hm : 0 < m} {hcop : Nat.Coprime m p} {E : UnramifiedCyclotomicExt p ℤ_[p] m}
    (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N] (hmN : m ∣ N)
    [Algebra B.RLoc (LOneK N m hmN)]
    (halg : algebraMap B.RLoc (LOneK N m hmN) = rLocToLOneK B hmN) :
    IsFractionRing (projectiveLineNormalization.overlapChart B.RLoc (jUnit hmN)) (LOneK N m hmN) := by
  have _ : IsFractionRing (projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN))
      (LOneK N m hmN) := isFractionRing_finiteChart_aux B hmN halg
  let A_fin := projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN)
  let rFin := projectiveLineNormalization.finiteChartRestriction B.RLoc (jUnit hmN)
  refine ⟨fun y ↦ IsUnit.mk0 _ fun h0 ↦ nonZeroDivisors.ne_zero y.2 (Subtype.ext h0),
    fun z ↦ ?_, fun hxy ↦ ⟨1, by simp [Subtype.ext hxy]⟩⟩
  obtain ⟨a, b, hb, hzd⟩ := IsFractionRing.div_surjective (A := A_fin) z
  have hb_ne0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  refine ⟨⟨rFin a, ⟨rFin b, mem_nonZeroDivisors_of_ne_zero fun hb' ↦
    hb_ne0 (Subtype.ext (by
      have hval := congrArg (fun x : projectiveLineNormalization.overlapChart B.RLoc (jUnit hmN) ↦
        (x : LOneK N m hmN)) hb'
      simpa [rFin, projectiveLineNormalization.coe_finiteChartRestriction] using hval))⟩⟩, ?_⟩
  rw [← hzd]
  change ((a : LOneK N m hmN) / (b : LOneK N m hmN)) *
      ((rFin b : projectiveLineNormalization.overlapChart B.RLoc (jUnit hmN)) : LOneK N m hmN) =
    ((rFin a : projectiveLineNormalization.overlapChart B.RLoc (jUnit hmN)) : LOneK N m hmN)
  rw [projectiveLineNormalization.coe_finiteChartRestriction,
    projectiveLineNormalization.coe_finiteChartRestriction]
  exact div_mul_cancel₀ _ fun h0 ↦ hb_ne0 (Subtype.ext h0)

/-- `R₀`-submodule `{ x : K | x ^ 12 * a₀ ∈ R₀ }` inside the fraction field `K`. -/
def root12Submodule (R₀ K : Type) [CommRing R₀] [IsDomain R₀] [IsIntegrallyClosed R₀]
    [Field K] [Algebra R₀ K] [IsFractionRing R₀ K] (a₀ : R₀) : Submodule R₀ K where
  carrier := {x : K | ∃ r : R₀, x ^ 12 * algebraMap R₀ K a₀ = algebraMap R₀ K r}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨rx, hrx⟩ ⟨ry, hry⟩
    have hterm : ∀ i ≤ 12, ∃ c : R₀,
        x ^ i * y ^ (12 - i) * algebraMap R₀ K a₀ = algebraMap R₀ K c := fun i hi ↦ by
      have hint : IsIntegral R₀ (x ^ i * y ^ (12 - i) * algebraMap R₀ K a₀) := by
        refine ⟨Polynomial.X ^ 12 - Polynomial.C (rx ^ i * ry ^ (12 - i)),
          Polynomial.monic_X_pow_sub_C _ (by decide), ?_⟩
        simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
        have h12 : i + (12 - i) = 12 := Nat.add_sub_of_le hi
        have hpow : (x ^ i * y ^ (12 - i) * algebraMap R₀ K a₀) ^ 12 =
            (x ^ 12 * algebraMap R₀ K a₀) ^ i * (y ^ 12 * algebraMap R₀ K a₀) ^ (12 - i) := by
          calc (x ^ i * y ^ (12 - i) * algebraMap R₀ K a₀) ^ 12
              = (x ^ 12) ^ i * (y ^ 12) ^ (12 - i) * (algebraMap R₀ K a₀) ^ (i + (12 - i)) := by
                rw [h12]; ring
            _ = _ := by rw [pow_add]; ring
        rw [hpow, hrx, hry, ← map_pow, ← map_pow, ← map_mul, sub_self]
      obtain ⟨c, hc⟩ := (IsIntegrallyClosed.isIntegral_iff (K := K)).mp hint
      exact ⟨c, hc.symm⟩
    refine ⟨∑ i ∈ Finset.range 13,
      if hi : i ≤ 12 then Nat.choose 12 i • (hterm i hi).choose else 0, ?_⟩
    rw [map_sum, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi12 : i ≤ 12 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [dite_eq_left hi12, map_nsmul, nsmul_eq_mul, ← (hterm i hi12).choose_spec]
    ring
  smul_mem' c {x} hx := by
    obtain ⟨r, hr⟩ := hx
    refine ⟨c ^ 12 * r, ?_⟩
    rw [Algebra.smul_def, mul_pow, mul_assoc, hr, map_mul, map_pow]

theorem moduleFinite_root12Submodule (R₀ K : Type) [CommRing R₀] [IsDomain R₀]
    [IsIntegrallyClosed R₀] [IsNoetherianRing R₀] [Field K] [Algebra R₀ K]
    [IsFractionRing R₀ K] {a₀ : R₀} (ha₀ : a₀ ≠ 0) :
    Module.Finite R₀ (root12Submodule R₀ K a₀) := by
  let aK : K := algebraMap R₀ K a₀
  have haK0 : aK ≠ 0 := (map_ne_zero_iff (algebraMap R₀ K) (IsFractionRing.injective R₀ K)).mpr ha₀
  have hx_mem (x : root12Submodule R₀ K a₀) : ∃ y : R₀, algebraMap R₀ K y = x.1 * aK := by
    obtain ⟨r, hr⟩ := x.2
    have hint : IsIntegral R₀ (x.1 * aK) := by
      refine ⟨Polynomial.X ^ 12 - Polynomial.C (r * a₀ ^ 11),
        Polynomial.monic_X_pow_sub_C _ (by decide), ?_⟩
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      have hpow : (x.1 * aK) ^ 12 = (x.1 ^ 12 * algebraMap R₀ K a₀) * aK ^ 11 := by
        dsimp only [aK]; ring
      rw [hpow, hr, ← map_pow, ← map_mul, sub_self]
    exact (IsIntegrallyClosed.isIntegral_iff (K := K)).mp hint
  let f : root12Submodule R₀ K a₀ →ₗ[R₀] R₀ :=
    { toFun := fun x ↦ (hx_mem x).choose
      map_add' := fun x y ↦ IsFractionRing.injective R₀ K (by
        rw [map_add, (hx_mem (x + y)).choose_spec, (hx_mem x).choose_spec,
          (hx_mem y).choose_spec]
        change (x.1 + y.1) * aK = x.1 * aK + y.1 * aK; ring)
      map_smul' := fun c x ↦ IsFractionRing.injective R₀ K (by
        rw [RingHom.id_apply, smul_eq_mul, map_mul, (hx_mem (c • x)).choose_spec,
          (hx_mem x).choose_spec]
        rw [Submodule.coe_smul, Algebra.smul_def]; ring) }
  have hfinj : Function.Injective f := fun x y h ↦ Subtype.ext <| by
    have hx := (hx_mem x).choose_spec
    have hy := (hx_mem y).choose_spec
    have hK := congrArg (algebraMap R₀ K) h
    change algebraMap R₀ K (hx_mem x).choose = algebraMap R₀ K (hx_mem y).choose at hK
    rw [hx, hy] at hK
    exact mul_right_cancel₀ haK0 hK
  exact Module.Finite.of_injective f hfinj

def root12RestrictHom {R₀ R₁ K : Type} [CommRing R₀] [IsDomain R₀]
    [IsIntegrallyClosed R₀] [CommRing R₁] [IsDomain R₁] [IsIntegrallyClosed R₁]
    [Field K] [Algebra R₀ K] [IsFractionRing R₀ K] [Algebra R₁ K] [IsFractionRing R₁ K]
    (φ : R₀ →+* R₁) (hφ : (algebraMap R₁ K).comp φ = algebraMap R₀ K) (a₀ : R₀) :
    ModuleCat.of R₀ (root12Submodule R₀ K a₀) ⟶
      (ModuleCat.restrictScalars φ).obj (ModuleCat.of R₁ (root12Submodule R₁ K (φ a₀))) :=
  ModuleCat.ofHom (X := root12Submodule R₀ K a₀)
    (Y := (ModuleCat.restrictScalars φ).obj (ModuleCat.of R₁ (root12Submodule R₁ K (φ a₀))))
    { toFun := fun x ↦ (⟨x.1, let ⟨r, hr⟩ := x.2; ⟨φ r, by
        rwa [← RingHom.comp_apply (algebraMap R₁ K) φ a₀,
          ← RingHom.comp_apply (algebraMap R₁ K) φ r, hφ]⟩⟩ : root12Submodule R₁ K (φ a₀))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun c x ↦ by
        rw [RingHom.id_apply]
        let rx₀ : root12Submodule R₁ K (φ a₀) := ⟨x.1, let ⟨r, hr⟩ := x.2; ⟨φ r, by
          rwa [← RingHom.comp_apply (algebraMap R₁ K) φ a₀,
            ← RingHom.comp_apply (algebraMap R₁ K) φ r, hφ]⟩⟩
        let rx : (ModuleCat.restrictScalars φ).obj (ModuleCat.of R₁ (root12Submodule R₁ K (φ a₀))) := rx₀
        have hsm : (c • rx : root12Submodule R₁ K (φ a₀)) = φ c • rx₀ :=
          ModuleCat.restrictScalars.smul_def φ c rx
        refine Eq.trans (Subtype.ext ?_) hsm.symm
        change (c • x).1 = (φ c • rx₀).1
        rw [Submodule.coe_smul, Submodule.coe_smul, Algebra.smul_def, Algebra.smul_def,
          ← RingHom.comp_apply (algebraMap R₁ K) φ c, hφ] }

theorem isLocalizedModule_root12RestrictHom {R₀ R₁ K : Type} [CommRing R₀] [IsDomain R₀]
    [IsIntegrallyClosed R₀] [CommRing R₁] [IsDomain R₁] [IsIntegrallyClosed R₁]
    [Field K] [Algebra R₀ K] [IsFractionRing R₀ K] [Algebra R₁ K] [IsFractionRing R₁ K]
    (φ : R₀ →+* R₁) (hφ : (algebraMap R₁ K).comp φ = algebraMap R₀ K) (u : R₀)
    (hloc : @IsLocalization R₀ _ (Submonoid.powers u) R₁ _ φ.toAlgebra) (a₀ : R₀) :
    IsLocalizedModule (Submonoid.powers u)
      (root12RestrictHom (R₀ := R₀) (R₁ := R₁) (K := K) φ hφ a₀).hom := by
  let _ : Algebra R₀ R₁ := φ.toAlgebra
  refine ⟨fun ⟨_, n, rfl⟩ ↦ ?_, fun y ↦ ?_, fun {x₁ x₂} h ↦ ⟨1, by
      rw [one_smul, one_smul]
      have hval : x₁.1 = x₂.1 := congrArg (fun z :
          (ModuleCat.restrictScalars φ).obj (ModuleCat.of R₁ (root12Submodule R₁ K (φ a₀))) ↦
        (z : root12Submodule R₁ K (φ a₀)).1) h
      exact Subtype.ext hval⟩⟩
  · have hu : IsUnit (φ u) :=
      @IsLocalization.map_units R₀ _ (Submonoid.powers u) R₁ _ φ.toAlgebra hloc ⟨u, 1, pow_one u⟩
    let v : R₁ˣ := (hu.pow n).unit
    let fInv : Module.End R₀
        ((ModuleCat.restrictScalars φ).obj (ModuleCat.of R₁ (root12Submodule R₁ K (φ a₀)))) :=
      { toFun := fun m ↦ ((v⁻¹ : R₁ˣ) : R₁) • (m : root12Submodule R₁ K (φ a₀))
        map_add' := fun _ _ ↦ smul_add _ _ _
        map_smul' := fun c m ↦ by
          change ((v⁻¹ : R₁ˣ) : R₁) • (φ c • (m : root12Submodule R₁ K (φ a₀))) =
            φ c • (((v⁻¹ : R₁ˣ) : R₁) • (m : root12Submodule R₁ K (φ a₀)))
          exact smul_comm _ _ _ }
    refine ⟨⟨algebraMap R₀ (Module.End R₀
        ((ModuleCat.restrictScalars φ).obj (ModuleCat.of R₁ (root12Submodule R₁ K (φ a₀))))) (u ^ n),
      fInv, ?_, ?_⟩, rfl⟩
    · ext m
      change φ (u ^ n) • (((v⁻¹ : R₁ˣ) : R₁) • (m : root12Submodule R₁ K (φ a₀))) = m
      rw [smul_smul, map_pow, show φ u ^ n = (v : R₁) from rfl, Units.mul_inv, one_smul]
    · ext m
      change ((v⁻¹ : R₁ˣ) : R₁) • (φ (u ^ n) • (m : root12Submodule R₁ K (φ a₀))) = m
      rw [smul_smul, map_pow, show φ u ^ n = (v : R₁) from rfl, Units.inv_mul, one_smul]
  · let y₀ : root12Submodule R₁ K (φ a₀) := y
    obtain ⟨r₁, hr₁⟩ := y₀.2
    obtain ⟨⟨s, _, n, rfl⟩, hns⟩ := @IsLocalization.surj R₀ _ (Submonoid.powers u) R₁ _ φ.toAlgebra hloc r₁
    have hus : φ u ^ n * r₁ = φ s := by
      simpa [RingHom.algebraMap_toAlgebra, mul_comm, map_pow] using hns
    have hy_mem : (φ u ^ n • y₀.1 : K) ∈ root12Submodule R₀ K a₀ := by
      refine ⟨u ^ (11 * n) * s, ?_⟩
      have h1 : algebraMap R₁ K (φ (u ^ n)) = algebraMap R₀ K (u ^ n) := by
        rw [← RingHom.comp_apply (algebraMap R₁ K) φ, hφ]
      have h2 : algebraMap R₁ K (φ a₀) = algebraMap R₀ K a₀ := by
        rw [← RingHom.comp_apply (algebraMap R₁ K) φ, hφ]
      have h3 : algebraMap R₁ K (φ s) = algebraMap R₀ K s := by
        rw [← RingHom.comp_apply (algebraMap R₁ K) φ, hφ]
      calc (φ u ^ n • y₀.1 : K) ^ 12 * algebraMap R₀ K a₀
          = (algebraMap R₀ K u ^ n) ^ 12 * y₀.1 ^ 12 * algebraMap R₀ K a₀ := by
            rw [Algebra.smul_def, mul_pow, ← map_pow φ, h1, map_pow]
        _ = algebraMap R₀ K (u ^ (11 * n)) *
              (algebraMap R₀ K (u ^ n) * (y₀.1 ^ 12 * algebraMap R₀ K a₀)) := by
            rw [map_pow, map_pow, ← pow_mul, show n * 12 = 11 * n + n by ring, pow_add]; ring
        _ = algebraMap R₀ K (u ^ (11 * n)) * (algebraMap R₁ K (φ u ^ n * r₁)) := by
            rw [← h1, ← h2, map_pow φ, hr₁, map_mul]
        _ = algebraMap R₀ K (u ^ (11 * n) * s) := by rw [hus, h3, map_mul]
    refine ⟨(⟨⟨_, hy_mem⟩, ⟨u ^ n, n, rfl⟩⟩ :
        root12Submodule R₀ K a₀ × Submonoid.powers u), ?_⟩
    have hsm : ((⟨u ^ n, n, rfl⟩ : Submonoid.powers u) • y : root12Submodule R₁ K (φ a₀)) =
        φ (u ^ n) • y₀ := ModuleCat.restrictScalars.smul_def φ (u ^ n) y
    refine Eq.trans hsm (Subtype.ext ?_)
    have hr_eq : (((root12RestrictHom (R₀ := R₀) (R₁ := R₁) (K := K) φ hφ a₀).hom
        ⟨φ u ^ n • y₀.1, hy_mem⟩ : root12Submodule R₁ K (φ a₀)).1) = φ u ^ n • y₀.1 := rfl
    rw [hr_eq, Submodule.coe_smul, Algebra.smul_def, Algebra.smul_def, map_pow]

end Root12Submodule

end Lib.HilbertModularForms.Silliman.DegreeOne
