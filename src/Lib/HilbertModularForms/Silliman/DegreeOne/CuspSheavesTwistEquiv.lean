module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesAction
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesTwistProj
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesTwistPullback
public import Lib.HilbertModularForms.Silliman.DegreeOne.ModularBaseForm
import Lib.HilbertModularForms.Silliman.DegreeOne.LOneKBaseFormsAllCusps
import Lib.HilbertModularForms.Silliman.DegreeOne.LOneKChartBase
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion

/-!
# Weight-Shift by `Δ^n` and Monoidal/Chart Section Helpers (`g = 1`)

1. `BaseCuspWeightForm.mulDeltaPow`, `mulDeltaPow_coe`, `mulDeltaPow_aFin`, `mulDeltaPow_aInf`.
2. `pfTensorLeftIso_hom_app_μ_tmul`, `preimage_opensRange_eq_of_commSq`,
   `pullbackInvTri_inv_pullbackSectionsLE`, `adj_homEquiv_symm_app_top_pullbackSections`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CongruenceSubgroup
  IsLocalRing Matrix.SpecialLinearGroup Opposite TauCeti TauCeti.AlgebraicGeometry
  TauCeti.ModularForm TauCeti.RiemannSurface TauCeti.SymmetricAlgebra TopologicalSpace
  UpperHalfPlane
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped MatrixGroups ModularForm nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section MulDeltaPow

variable {p m : ℕ} [Fact p.Prime] [NeZero m] {hm : 0 < m} {hcop : Nat.Coprime m p}
  {E : UnramifiedCyclotomicExt p ℤ_[p] m}

private lemma ext_ofQuotient_gOne {N : ℕ}
    {F G : MeromorphicFunction ((CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient}
    (h : ∀ τ : ℍ, F (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ τ)) =
      G (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ τ))) :
    F = G :=
  DFunLike.coe_injective <| F.continuous.ext_on Subgroup.CompactifiedQuotient.dense_range_ofQuotient
    G.continuous (by
      rintro _ ⟨p, rfl⟩
      induction p using Quotient.inductionOn with | h τ => exact h τ)

/-- Level-`N` restriction of Ramanujan's discriminant `Δ` of weight `12`. -/
def deltaLevel (N : ℕ) [NeZero N] : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) 12 :=
  _root_.ModularForm.restrict (Subgroup.map_le_range (mapGL ℝ) (Gamma1 N))
    (CuspForm.toModularFormₗ CuspForm.discriminant)

lemma deltaLevel_qExpansion_int (N : ℕ) [NeZero N] (n : ℕ) :
    ∃ z : ℤ, (qExpansion 1 (deltaLevel N)).coeff n = z := by
  change ∃ z : ℤ, (qExpansion 1 (CuspForm.discriminant : ℍ → ℂ)).coeff n = z
  rw [CuspForm.coe_discriminant]
  simpa only [eq_comm] using TauCeti.ModularForm.exists_discriminant_qExpansion_coeff_eq_intCast n

lemma deltaLevel_mem_integralAtCusps (R : Subring ℂ) (N : ℕ) [NeZero N] :
    deltaLevel N ∈ integralAtCusps R ((Gamma1 N).map (mapGL ℝ)) 12 := by
  rw [deltaLevel, restrict_mem_integralAtCusps_iff, mem_integralAtCusps_SL2Z_iff]
  intro i
  change (qExpansion 1 (CuspForm.discriminant : ℍ → ℂ)).coeff i ∈ R
  rw [CuspForm.coe_discriminant]
  obtain ⟨z, hz⟩ := TauCeti.ModularForm.exists_discriminant_qExpansion_coeff_eq_intCast i
  exact hz ▸ intCast_mem R z

omit [NeZero m] in
lemma qExpansion_mul_mem_cyc {N : ℕ} [NeZero N] {w₁ w₂ : ℕ}
    (f₁ : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) (w₁ : ℤ))
    (f₂ : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) (w₂ : ℤ))
    (hf₁_q : ∀ i : ℕ, (qExpansion 1 f₁).coeff i ∈ Subfield.closure {z : ℂ | z ^ m = 1})
    (hf₂_q : ∀ i : ℕ, (qExpansion 1 f₂).coeff i ∈ Subfield.closure {z : ℂ | z ^ m = 1}) :
    ∀ i : ℕ, (qExpansion 1 (_root_.ModularForm.mcast (by push_cast; ring) (f₁.mul f₂) :
      _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) ((w₁ + w₂ : ℕ) : ℤ))).coeff i ∈
      Subfield.closure {z : ℂ | z ^ m = 1} := by
  have h1 : (1 : ℝ) ∈ ((Gamma1 N).map (mapGL ℝ)).strictPeriods :=
    TauCeti.one_mem_strictPeriods_Gamma1_map N
  have hq : qExpansion 1 (_root_.ModularForm.mcast (by push_cast; ring) (f₁.mul f₂) :
      _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) ((w₁ + w₂ : ℕ) : ℤ)) =
      qExpansion 1 f₁ * qExpansion 1 f₂ := by
    change qExpansion 1 ((f₁ : ℍ → ℂ) * (f₂ : ℍ → ℂ)) = _
    exact _root_.ModularForm.qExpansion_mul_coe one_pos h1 f₁ f₂
  intro i; rw [hq, PowerSeries.coeff_mul]
  exact (Subfield.closure {z : ℂ | z ^ m = 1}).sum_mem fun x _ ↦
    (Subfield.closure {z : ℂ | z ^ m = 1}).mul_mem (hf₁_q x.1) (hf₂_q x.2)

lemma diamondOp_mul_discriminant_raw {N : ℕ} [NeZero N] {w : ℕ} (n : ℕ)
    (f : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) (w : ℤ))
    (f' : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) ((w + 12 * n : ℕ) : ℤ))
    (hf' : ∀ τ : ℍ, f' τ = f τ * _root_.ModularForm.discriminant τ ^ n)
    (a : (ZMod N)ˣ) (τ : ℍ) :
    diamondOp ((w + 12 * n : ℕ) : ℤ) a f' τ =
      diamondOp (w : ℤ) a f τ * _root_.ModularForm.discriminant τ ^ n := by
  obtain ⟨γ, hγ⟩ := exists_sl2z_lift_diagSL N a
  obtain ⟨hγ0, hγu⟩ := gamma0Map_lift_diagSL a hγ
  rw [congrFun (coe_diamondOp ((w + 12 * n : ℕ) : ℤ) a ⟨γ, hγ0⟩ hγu f') τ,
    congrFun (coe_diamondOp (w : ℤ) a ⟨γ, hγ0⟩ hγu f) τ]
  have hdet : |(Matrix.GeneralLinearGroup.det (mapGL ℝ γ) : ℝ)| = 1 := by
    change |Matrix.det (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ : Matrix (Fin 2) (Fin 2) ℝ)| = 1
    rw [Matrix.SpecialLinearGroup.det_coe, abs_one]
  have hD1 : (_root_.ModularForm.discriminant : ℍ → ℂ) ∣[(12 : ℤ)] mapGL ℝ γ =
      _root_.ModularForm.discriminant := by
    rw [← CuspForm.coe_discriminant]
    exact CuspForm.discriminant.slash_action_eq' (mapGL ℝ γ) ⟨γ, rfl⟩
  have hD_slash : ∀ k : ℕ, ((_root_.ModularForm.discriminant : ℍ → ℂ) ^ k) ∣[((12 * k : ℕ) : ℤ)] mapGL ℝ γ =
      (_root_.ModularForm.discriminant : ℍ → ℂ) ^ k := fun k ↦ by
    induction k with
    | zero => ext z; simp [_root_.ModularForm.slash_apply]
    | succ k ih =>
      have hk : ((12 * (k + 1) : ℕ) : ℤ) = ((12 * k : ℕ) : ℤ) + 12 := by push_cast; ring
      have hm := _root_.ModularForm.mul_slash ((12 * k : ℕ) : ℤ) 12 (mapGL ℝ γ)
        ((_root_.ModularForm.discriminant : ℍ → ℂ) ^ k) _root_.ModularForm.discriminant
      rw [hdet, one_smul] at hm; rw [hk, pow_succ, hm, ih, hD1]
  have hfun : (f' : ℍ → ℂ) = (f : ℍ → ℂ) * (_root_.ModularForm.discriminant : ℍ → ℂ) ^ n := funext hf'
  have hw_eq : ((w + 12 * n : ℕ) : ℤ) = (w : ℤ) + ((12 * n : ℕ) : ℤ) := by push_cast; ring
  have hm := _root_.ModularForm.mul_slash (w : ℤ) ((12 * n : ℕ) : ℤ) (mapGL ℝ γ)
    (f : ℍ → ℂ) ((_root_.ModularForm.discriminant : ℍ → ℂ) ^ n)
  rw [hdet, one_smul] at hm; rw [hfun, hw_eq, hm, hD_slash n]; rfl

/-- Multiply a `BaseCuspWeightForm B pe w` by `Δ^n`, giving weight `w + 12 * n`. -/
def BaseCuspWeightForm.mulDeltaPow {B : RLocCyclotomicBridge p hm hcop E} {pe w : ℕ} [NeZero pe]
    (W : BaseCuspWeightForm B pe w) (n : ℕ) : BaseCuspWeightForm B pe (w + 12 * n) :=
  match n with
  | 0 => W
  | n + 1 =>
    let N := pe * m
    let hmN : m ∣ N := dvd_mul_left m pe
    let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
    let hw_pow : ((n + 1 : ℕ) • (12 : ℤ)) = (((n + 1) * 12 : ℕ) : ℤ) := by
      rw [nsmul_eq_mul]; push_cast; ring
    let Δpow : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) (((n + 1) * 12 : ℕ) : ℤ) :=
      _root_.ModularForm.mcast hw_pow ((deltaLevel N).pow (n + 1))
    let hw_sum : (w : ℤ) + (((n + 1) * 12 : ℕ) : ℤ) = ((w + 12 * (n + 1) : ℕ) : ℤ) := by
      push_cast; ring
    let F' : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) ((w + 12 * (n + 1) : ℕ) : ℤ) :=
      _root_.ModularForm.mcast hw_sum (W.F.mul Δpow)
    have hF'coe : ∀ τ : ℍ, F' τ = W.F τ * _root_.ModularForm.discriminant τ ^ (n + 1) := fun τ ↦ by
      rw [show F' = _root_.ModularForm.mcast hw_sum (W.F.mul Δpow) from rfl,
        _root_.ModularForm.coe_mcast, _root_.ModularForm.coe_mul, Pi.mul_apply,
        show Δpow = _root_.ModularForm.mcast hw_pow ((deltaLevel N).pow (n + 1)) from rfl,
        _root_.ModularForm.coe_mcast, _root_.ModularForm.coe_pow, Pi.pow_apply]
      change W.F τ * ((CuspForm.discriminant : ℍ → ℂ) τ) ^ (n + 1) = _
      rw [congrFun CuspForm.coe_discriminant τ]
    have hF'0 : F' ≠ 0 := fun h0 ↦ W.hF0 <| _root_.ModularForm.ext fun τ ↦ by
      have h := congrArg (fun g : _root_.ModularForm _ _ ↦ g τ) h0
      rw [hF'coe] at h
      exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ (_root_.ModularForm.discriminant_ne_zero τ))
    have hΔq : ∀ i : ℕ, (qExpansion 1 (deltaLevel N)).coeff i ∈
        Subfield.closure {z : ℂ | z ^ m = 1} := fun i ↦
      let ⟨z, hz⟩ := deltaLevel_qExpansion_int N i
      hz ▸ (Subfield.closure {z : ℂ | z ^ m = 1}).intCast_mem z
    have hΔpow_q : ∀ i : ℕ, (qExpansion 1 Δpow).coeff i ∈
        Subfield.closure {z : ℂ | z ^ m = 1} := fun i ↦ by
      change (qExpansion 1 ((deltaLevel N).pow (n + 1))).coeff i ∈ _
      exact pow_qExpansion_mem_subfield (n + 1) (deltaLevel N) hΔq i
    have hF'_q : ∀ i : ℕ, (qExpansion 1 F').coeff i ∈ Subfield.closure {z : ℂ | z ^ m = 1} :=
      qExpansion_mul_mem_cyc W.F Δpow W.hF_q hΔpow_q
    have hΔint : ∀ (L : ℕ) [NeZero L] (hmL : m ∣ L) (C : CuspLocalLiftBridge B hmL),
        Δpow ∈ integralAtCusps C.rNToComplex.range ((Gamma1 N).map (mapGL ℝ))
          (((n + 1) * 12 : ℕ) : ℤ) := fun _ _ _ _ ↦
      pow_mem_integralAtCusps (Nat.succ_pos n) (deltaLevel_mem_integralAtCusps _ N)
    have hF'_int : ∀ (L : ℕ) [NeZero L] (hmL : m ∣ L), 12 * p * (p - 1) ∣ L →
        ∀ C : CuspLocalLiftBridge B hmL,
        F' ∈ integralAtCusps C.rNToComplex.range ((Gamma1 N).map (mapGL ℝ))
          ((w + 12 * (n + 1) : ℕ) : ℤ) := fun L _ hmL hLp C ↦ by
      rw [show F' = _root_.ModularForm.mcast hw_sum (W.F.mul Δpow) from rfl,
        mcast_mem_integralAtCusps_iff hw_sum]
      exact mul_mem_integralAtCusps (W.hF_int L hmL hLp C) (hΔint L hmL C)
    have hFa_eq (a : (ZMod N)ˣ) :
        diamondOp ((w + 12 * (n + 1) : ℕ) : ℤ) a F' =
          _root_.ModularForm.mcast hw_sum ((diamondOp (w : ℤ) a W.F).mul Δpow) :=
      _root_.ModularForm.ext fun τ ↦ by
        rw [diamondOp_mul_discriminant_raw (n + 1) W.F F' hF'coe a τ,
          _root_.ModularForm.coe_mcast, _root_.ModularForm.coe_mul, Pi.mul_apply,
          show Δpow = _root_.ModularForm.mcast hw_pow ((deltaLevel N).pow (n + 1)) from rfl,
          _root_.ModularForm.coe_mcast, _root_.ModularForm.coe_pow, Pi.pow_apply]
        change diamondOp (w : ℤ) a W.F τ * _root_.ModularForm.discriminant τ ^ (n + 1) =
          diamondOp (w : ℤ) a W.F τ * ((CuspForm.discriminant : ℍ → ℂ) τ) ^ (n + 1)
        rw [congrFun CuspForm.coe_discriminant τ]
    have hFa_q : ∀ (a : (ZMod N)ˣ) (i : ℕ),
        (qExpansion 1 (diamondOp ((w + 12 * (n + 1) : ℕ) : ℤ) a F')).coeff i ∈
          Subfield.closure {z : ℂ | z ^ m = 1} := fun a i ↦ by
      rw [hFa_eq a]; exact qExpansion_mul_mem_cyc _ Δpow (W.hFa_q a) hΔpow_q i
    have hFa_int : ∀ (a : (ZMod N)ˣ) (L : ℕ) [NeZero L] (hmL : m ∣ L),
        12 * p * (p - 1) ∣ L → ∀ C : CuspLocalLiftBridge B hmL,
        diamondOp ((w + 12 * (n + 1) : ℕ) : ℤ) a F' ∈
          integralAtCusps C.rNToComplex.range ((Gamma1 N).map (mapGL ℝ))
            ((w + 12 * (n + 1) : ℕ) : ℤ) := fun a L _ hmL hLp C ↦ by
      rw [hFa_eq a, mcast_mem_integralAtCusps_iff hw_sum]
      exact mul_mem_integralAtCusps (W.hFa_int a L hmL hLp C) (hΔint L hmL C)
    have haFin' : (W.aFin : LOneK N m hmN) = mfPow12DivDelta hmN (w + 12 * (n + 1)) F' hF'_q := by
      rw [W.haFin]
      apply Subtype.ext; apply Subtype.ext
      refine ext_ofQuotient_gOne fun τ ↦ ?_
      rw [coe_mfPow12DivDelta, coe_mfPow12DivDelta, IsWeakForm.meromorphicFunction_ofQuotient_mk,
        IsWeakForm.meromorphicFunction_ofQuotient_mk]
      simp only [Pi.mul_apply, _root_.ModularForm.coe_mcast, _root_.ModularForm.coe_pow, Pi.pow_apply]
      rw [hF'coe τ]
      have hD0 : _root_.ModularForm.discriminant τ ≠ 0 := _root_.ModularForm.discriminant_ne_zero τ
      have hz : (-((w + 12 * (n + 1) : ℕ) : ℤ)) = -((w : ℕ) : ℤ) + (-12 : ℤ) * ((n + 1 : ℕ) : ℤ) := by
        push_cast; ring
      have hD_cancel : _root_.ModularForm.discriminant τ ^ ((n + 1) * 12) *
          _root_.ModularForm.discriminant τ ^ (-12 * ((n + 1 : ℕ) : ℤ)) = 1 := by
        rw [← zpow_natCast _ ((n + 1) * 12), ← zpow_add₀ hD0,
          show (((n + 1) * 12 : ℕ) : ℤ) + -12 * ((n + 1 : ℕ) : ℤ) = 0 by push_cast; ring, zpow_zero]
      congr 1
      rw [mul_pow, ← pow_mul, hz, zpow_add₀ hD0]
      symm
      calc W.F τ ^ 12 * _root_.ModularForm.discriminant τ ^ ((n + 1) * 12) *
            (_root_.ModularForm.discriminant τ ^ (-((w : ℕ) : ℤ)) *
              _root_.ModularForm.discriminant τ ^ (-12 * ((n + 1 : ℕ) : ℤ)))
          = W.F τ ^ 12 * _root_.ModularForm.discriminant τ ^ (-((w : ℕ) : ℤ)) *
              (_root_.ModularForm.discriminant τ ^ ((n + 1) * 12) *
                _root_.ModularForm.discriminant τ ^ (-12 * ((n + 1 : ℕ) : ℤ))) := by ring
        _ = W.F τ ^ 12 * _root_.ModularForm.discriminant τ ^ (-((w : ℕ) : ℤ)) := by
            rw [hD_cancel, mul_one]
    let jInvInf := ((jUnit (N := N) hmN)⁻¹).integralClosureAdjoinGen B.RLoc
    let aInf' := W.aInf * jInvInf ^ (12 * (n + 1))
    have haInf' : (aInf' : LOneK N m hmN) = mfPow12DivE4 hmN (w + 12 * (n + 1)) F' hF'_q := by
      change (W.aInf : LOneK N m hmN) *
          ((((jUnit hmN)⁻¹).integralClosureAdjoinGen B.RLoc : _) : LOneK N m hmN) ^ (12 * (n + 1)) = _
      rw [W.haInf, Units.coe_integralClosureAdjoinGen]
      change (mfPow12DivDelta hmN w W.F W.hF_q / (jUnit hmN : (LOneK N m hmN)ˣ).1 ^ w) *
          (((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ).1) ^ (12 * (n + 1)) =
        mfPow12DivDelta hmN (w + 12 * (n + 1)) F' hF'_q /
          (jUnit hmN : (LOneK N m hmN)ˣ).1 ^ (w + 12 * (n + 1))
      rw [← W.haFin, haFin', pow_add, div_eq_mul_inv, div_eq_mul_inv, mul_inv,
        Units.val_inv_eq_inv_val, ← inv_pow]
      ring
    { F := F', hF0 := hF'0, hF_q := hF'_q, hF_int := hF'_int, hFa_q := hFa_q, hFa_int := hFa_int,
      aFin := W.aFin, haFin := haFin', aInf := aInf', haInf := haInf' }

lemma mulDeltaPow_coe {B : RLocCyclotomicBridge p hm hcop E} {pe w : ℕ} [NeZero pe]
    (W : BaseCuspWeightForm B pe w) (n : ℕ) (τ : ℍ) :
    (W.mulDeltaPow n).F τ = W.F τ * _root_.ModularForm.discriminant τ ^ n := by
  cases n with
  | zero => simp [BaseCuspWeightForm.mulDeltaPow]
  | succ k =>
    dsimp only [BaseCuspWeightForm.mulDeltaPow]
    rw [_root_.ModularForm.coe_mcast, _root_.ModularForm.coe_mul, Pi.mul_apply,
      _root_.ModularForm.coe_mcast, _root_.ModularForm.coe_pow, Pi.pow_apply]
    change W.F τ * ((CuspForm.discriminant : ℍ → ℂ) τ) ^ (k + 1) = _
    rw [congrFun CuspForm.coe_discriminant τ]

lemma mulDeltaPow_aFin {B : RLocCyclotomicBridge p hm hcop E} {pe w : ℕ} [NeZero pe]
    (W : BaseCuspWeightForm B pe w) (n : ℕ) : (W.mulDeltaPow n).aFin = W.aFin := by
  cases n <;> rfl

lemma mulDeltaPow_aInf {B : RLocCyclotomicBridge p hm hcop E} {pe w : ℕ} [NeZero pe]
    (W : BaseCuspWeightForm B pe w) (n : ℕ) :
    ((W.mulDeltaPow n).aInf : LOneK (pe * m) m (dvd_mul_left m pe)) =
      (W.aInf : LOneK (pe * m) m (dvd_mul_left m pe)) *
        ((((jUnit (N := pe * m) (dvd_mul_left m pe))⁻¹ : _) :
          LOneK (pe * m) m (dvd_mul_left m pe)) ^ (12 * n)) := by
  cases n with
  | zero => simp [BaseCuspWeightForm.mulDeltaPow]
  | succ k =>
    let hmN := dvd_mul_left m pe
    let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
    change (W.aInf : LOneK _ m hmN) *
        ((((jUnit hmN)⁻¹).integralClosureAdjoinGen B.RLoc : _) : LOneK _ m hmN) ^ (12 * (k + 1)) = _
    rw [Units.coe_integralClosureAdjoinGen]

end MulDeltaPow

section ColimTwistEquivariance

variable {p m : ℕ} [Fact p.Prime] [NeZero m] {hm : 0 < m} {hcop : Nat.Coprime m p}
  {E : UnramifiedCyclotomicExt p ℤ_[p] m}

lemma μ_natural_apply {X : Scheme.{0}} (U : X.Opens) {A B C D : X.Modules}
    (f : A ⟶ B) (g : C ⟶ D) (a : Γ(A, U)) (b : Γ(C, U)) :
    (f ⊗ₘ g).app U ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) A C).hom (a ⊗ₜ b)) =
      (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) B D).hom (f.app U a ⊗ₜ g.app U b) :=
  congrArg (fun φ : (Scheme.Modules.sectionsFunctor U).obj A ⊗
      (Scheme.Modules.sectionsFunctor U).obj C ⟶ (Scheme.Modules.sectionsFunctor U).obj (B ⊗ D) ↦
    φ.hom (a ⊗ₜ b)) (Functor.LaxMonoidal.μ_natural (Scheme.Modules.sectionsFunctor U) f g).symm

lemma pfTensorLeftIso_hom_app_μ_tmul {X Y : Scheme.{0}} (f : X ⟶ Y)
    (E : FiniteLocallyFreeSheaf Y) (N : X.Modules) (U : Y.Opens)
    (e : Γ(E.obj, U)) (n : Γ((Scheme.Modules.pushforward f).obj N, U)) :
    ((pfTensorLeftIso f E).hom.app N).app U
        ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U)
          E.obj ((Scheme.Modules.pushforward f).obj N)).hom (e ⊗ₜ n)) =
      (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor (f ⁻¹ᵁ U))
          ((FiniteLocallyFreeSheaf.pullback f).obj E).obj N).hom
        (((eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f E).symm).hom.app (f ⁻¹ᵁ U)
          (f.pullbackSections E.obj U e)) ⊗ₜ n) := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  rw [pfTensorLeftIso_hom_app_eq f E N]
  erw [Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply]
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  have hδ := Scheme.Hom.δ_app_pullbackSections_μ f E.obj U ((Scheme.Modules.pushforward f).obj N) e n
  erw [hδ, μ_natural_apply]
  congr 2
  rw [← Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply, Adjunction.homEquiv_unit]
  exact congrArg (fun φ : (Scheme.Modules.pushforward f).obj N ⟶ (Scheme.Modules.pushforward f).obj N ↦
    φ.app U n) (adj.right_triangle_components N)

lemma preimage_opensRange_eq_of_commSq {F : WalkingSpan ⥤ Scheme.{0}} [HasColimit F]
    (q : WalkingPair) (σ : colimit F ⟶ colimit F) [IsIso σ]
    (σ_q : F.obj (.some q) ⟶ F.obj (.some q)) [IsIso σ_q]
    [IsOpenImmersion (colimit.ι F (.some q))]
    (hw : σ_q ≫ colimit.ι F (.some q) = colimit.ι F (.some q) ≫ σ) :
    σ ⁻¹ᵁ (colimit.ι F (.some q)).opensRange = (colimit.ι F (.some q)).opensRange := by
  ext x
  change σ x ∈ Set.range (colimit.ι F (.some q)) ↔ x ∈ Set.range (colimit.ι F (.some q))
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨inv σ_q y, (ConcreteCategory.bijective_of_isIso σ.base).1 ?_⟩
    have hc := congrArg (fun f : F.obj (.some q) ⟶ colimit F ↦ f (inv σ_q y)) hw.symm
    change (colimit.ι F (.some q) ≫ σ) (inv σ_q y) = (σ_q ≫ colimit.ι F (.some q)) (inv σ_q y) at hc
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at hc
    rw [hc]
    have hinv : σ_q (inv σ_q y) = y :=
      congrArg (fun f : F.obj (.some q) ⟶ F.obj (.some q) ↦ f y) (IsIso.inv_hom_id σ_q)
    rw [hinv, hy]
  · rintro ⟨y, rfl⟩
    exact ⟨σ_q y, congrArg (fun f : F.obj (.some q) ⟶ colimit F ↦ f y) hw⟩

lemma pullbackInvTri_inv_pullbackSectionsLE {X Y : Scheme.{0}} (α : X ⟶ X) (π : X ⟶ Y)
    (hπ : α ≫ π = π) (A : Y.Modules) (W : Y.Opens) (U : X.Opens) (hU : U ≤ π ⁻¹ᵁ W)
    (s : Γ(A, W)) :
    ((pullbackInvTri α π hπ A).inv).app (α ⁻¹ᵁ U)
        (α.pullbackSections ((Scheme.Modules.pullback π).obj A) U
          (π.pullbackSectionsLE A W U hU s)) =
      π.pullbackSectionsLE A W (α ⁻¹ᵁ U)
        ((α.preimage_mono hU).trans (by rw [← Scheme.Hom.comp_preimage, hπ])) s := by
  dsimp only [pullbackInvTri, Iso.trans_inv, Iso.symm_inv, Iso.app_inv, Iso.app_hom]
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    ← Scheme.Hom.pullbackSectionsLE_self α ((Scheme.Modules.pullback π).obj A) U,
    Scheme.Hom.pullbackSectionsLE_comp_hom π A W α U hU le_rfl s]
  have h0 : ((Scheme.Modules.pullbackCongr hπ.symm).inv.app A) =
      (Scheme.Modules.pullbackCongr hπ).hom.app A := rfl
  rw [h0]
  exact Scheme.Hom.pullbackSectionsLE_congr (α ≫ π) A W (α ⁻¹ᵁ U) _ hπ s

lemma whiskerLeft_app_μ {X : Scheme.{0}} (U : X.Opens) (E : X.Modules) {A B : X.Modules}
    (f : A ⟶ B) (e : Γ(E, U)) (a : Γ(A, U)) :
    (E ◁ f).app U ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) E A).hom (e ⊗ₜ a)) =
      (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) E B).hom (e ⊗ₜ f.app U a) := by
  rw [← id_tensorHom, μ_natural_apply]; rfl

lemma tensor_presheaf_map_eqToHom_μ {X : Scheme.{0}} (A B : X.Modules)
    {W V : X.Opens} (p : W = V) (a : Γ(A, V)) (b : Γ(B, V)) :
    (A ⊗ B).presheaf.map (eqToHom p).op
        ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor V) A B).hom (a ⊗ₜ b)) =
      (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) A B).hom
        (A.presheaf.map (eqToHom p).op a ⊗ₜ B.presheaf.map (eqToHom p).op b) := by
  subst p
  erw [eqToHom_refl, op_id, ConcreteCategory.congr_hom ((A ⊗ B).presheaf.map_id (op W)),
    ConcreteCategory.congr_hom (A.presheaf.map_id (op W)),
    ConcreteCategory.congr_hom (B.presheaf.map_id (op W))]
  rfl

lemma adj_homEquiv_symm_app_top_pullbackSections {X Y : Scheme.{0}} (f : X ⟶ Y)
    (M : Y.Modules) (N : X.Modules) (π : M ⟶ (Scheme.Modules.pushforward f).obj N)
    (U : Y.Opens) (hU : f ⁻¹ᵁ U = ⊤) (d : Γ(M, U)) :
    (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv M N).symm π).app ⊤
        (f.pullbackSectionsLE M U ⊤ hU.ge d) =
      (N.presheaf.mapIso (eqToIso hU).op).inv (π.app U d) := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  have hnat : ((adj.homEquiv M N).symm π).app ⊤
      (((Scheme.Modules.pullback f).obj M).presheaf.map (eqToHom hU.symm).op (f.pullbackSections M U d)) =
      N.presheaf.map (eqToHom hU.symm).op
        (((adj.homEquiv M N).symm π).app (f ⁻¹ᵁ U) (f.pullbackSections M U d)) :=
    NatTrans.naturality_apply ((adj.homEquiv M N).symm π).mapPresheaf
      (eqToHom hU.symm).op (f.pullbackSections M U d)
  have h0 : ((adj.homEquiv M N).symm π).app (f ⁻¹ᵁ U) (f.pullbackSections M U d) = π.app U d := by
    rw [← Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply, Equiv.apply_symm_apply]
  rw [Scheme.Hom.pullbackSectionsLE_apply]
  exact hnat.trans ((congrArg (N.presheaf.map (eqToHom hU.symm).op) h0).trans rfl)

end ColimTwistEquivariance

end Lib.HilbertModularForms.Silliman.DegreeOne
