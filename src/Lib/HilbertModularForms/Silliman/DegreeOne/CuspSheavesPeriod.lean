module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesTwist
public import Lib.HilbertModularForms.Silliman.DegreeOne.ModularBaseFormCoprime
public import Lib.HilbertModularForms.Silliman.DegreeOne.LOneKBaseFormsAllCusps
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

/-!
# Periodic Weight-Shift Tower on `Y_mid` via `Δ^{D * q}` (`g = 1`)

Constructs:
1. Period `m_per B := 6 * (vgMid B (pe * m)).D` and residue base forms `W_r B hcase r` of weight
   `2 * r.1 + 13` for `r : Fin (m_per B)`.
2. Shifted forms `W_qr B hcase q r` of weight `(2 * r.1 + 13) + 12 * (D * q)` built by
   multiplying `W_r` by `Δ^{D * q}`, preserving `aFin` and twisting `aInf` by `(j⁻¹)^{12 * D * q}`.
3. Equivariant `Γ(yMid, ⊤)`-linear equivalences `eA_loc B hcase q r` identifying `A_loc` at
   `2 * (m_per * q + r.1) + 1` with `Γ(ℒ_mid^{⊗ q} ⊗ ℰ₀ (W_r r), ⊤)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CongruenceSubgroup Matrix.SpecialLinearGroup
  MonoidalCategory OnePoint Subgroup.CompactifiedQuotient TauCeti TauCeti.AlgebraicGeometry
  TauCeti.ModularForm TauCeti.RiemannSurface UpperHalfPlane
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped MatrixGroups ModularForm

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section PeriodShiftForms

attribute [local instance] trivMulActionFinTwo

variable {p pe m : ℕ} [Fact p.Prime] [NeZero pe] [NeZero m] {hm : 0 < m}
  {hcop : Nat.Coprime m p} {E : UnramifiedCyclotomicExt p ℤ_[p] m}

lemma discriminantPow_qExpansion_int (n i : ℕ) :
    ∃ z : ℤ, (qExpansion 1 (_root_.ModularForm.pow
        (_root_.CuspForm.discriminant : _root_.ModularForm 𝒮ℒ 12) n)).coeff i = z := by
  let Δ : _root_.ModularForm 𝒮ℒ 12 := _root_.CuspForm.discriminant
  let P : PowerSeries ℤ :=
    PowerSeries.mk fun k ↦ (TauCeti.ModularForm.exists_discriminant_qExpansion_coeff_eq_intCast k).choose
  have hP : P.map (Int.castRingHom ℂ) = qExpansion 1 _root_.ModularForm.discriminant :=
    PowerSeries.ext fun k ↦ by
      simpa [P] using (TauCeti.ModularForm.exists_discriminant_qExpansion_coeff_eq_intCast k).choose_spec.symm
  have hq : qExpansion 1 (_root_.ModularForm.pow Δ n) = (P ^ n).map (Int.castRingHom ℂ) := by
    have hΔ_coe : qExpansion 1 Δ = qExpansion 1 _root_.ModularForm.discriminant := by congr 1
    rw [map_pow, hP, ← hΔ_coe]
    simpa using _root_.ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL Δ n
  refine ⟨(P ^ n).coeff i, ?_⟩
  rw [hq, PowerSeries.coeff_map]; rfl

lemma discriminantPow_mcast_qExpansion_int (n i : ℕ) :
    ∃ z : ℤ, (qExpansion 1 (_root_.ModularForm.mcast (by push_cast; ring :
        (n : ℤ) * 12 = ((12 * n : ℕ) : ℤ))
      (_root_.ModularForm.pow (_root_.CuspForm.discriminant : _root_.ModularForm 𝒮ℒ 12) n))).coeff i = z := by
  simpa using discriminantPow_qExpansion_int n i

lemma mul_qExpansion_mem_closure {pe w n : ℕ} [NeZero pe]
    (hw : (w : ℤ) + ((12 * n : ℕ) : ℤ) = ((w + 12 * n : ℕ) : ℤ))
    (F : _root_.ModularForm ((Gamma1 (pe * m)).map (mapGL ℝ)) (w : ℤ))
    (hF_q : ∀ k : ℕ, (qExpansion 1 F).coeff k ∈ Subfield.closure {z : ℂ | z ^ m = 1})
    (Δn : _root_.ModularForm ((Gamma1 (pe * m)).map (mapGL ℝ)) ((12 * n : ℕ) : ℤ))
    (hΔ_q : ∀ k : ℕ, ∃ z : ℤ, (qExpansion 1 Δn).coeff k = z) :
    ∀ k : ℕ, (qExpansion 1 (_root_.ModularForm.mcast hw (F.mul Δn))).coeff k ∈
      Subfield.closure {z : ℂ | z ^ m = 1} := by
  intro k
  let Km := Subfield.closure {z : ℂ | z ^ m = 1}
  have hq : qExpansion 1 (_root_.ModularForm.mcast hw (F.mul Δn)) =
      qExpansion 1 F * qExpansion 1 Δn := by
    change qExpansion 1 (F.mul Δn : ℍ → ℂ) = _
    simpa using _root_.ModularForm.qExpansion_mul_coe one_pos
      (TauCeti.one_mem_strictPeriods_Gamma1_map (pe * m)) F Δn
  rw [hq, PowerSeries.coeff_mul]
  exact Km.sum_mem fun x _ ↦ Km.mul_mem (hF_q x.1)
    (let ⟨z, hz⟩ := hΔ_q x.2; hz ▸ Km.intCast_mem z)

private lemma coe_mcast_slash {Γ : Subgroup (GL (Fin 2) ℝ)} {k₁ k₂ : ℤ} (h : k₁ = k₂)
    (f : _root_.ModularForm Γ k₁) (g : GL (Fin 2) ℝ) :
    (((_root_.ModularForm.mcast h f : _root_.ModularForm Γ k₂) : ℍ → ℂ) ∣[k₂] g) =
      ((f : ℍ → ℂ) ∣[k₁] g) := by
  subst h; rfl

lemma diamondOp_mul_discriminantPow {N w n : ℕ} [NeZero N]
    (hw : (w : ℤ) + ((12 * n : ℕ) : ℤ) = ((w + 12 * n : ℕ) : ℤ))
    (F : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) (w : ℤ)) (a : (ZMod N)ˣ) :
    let Δ0 : _root_.ModularForm 𝒮ℒ ((12 * n : ℕ) : ℤ) :=
      _root_.ModularForm.mcast (by push_cast; ring)
        (_root_.ModularForm.pow (_root_.CuspForm.discriminant : _root_.ModularForm 𝒮ℒ 12) n)
    let Δn : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) ((12 * n : ℕ) : ℤ) :=
      _root_.ModularForm.restrict
        ((Subgroup.map_mono le_top).trans_eq (Subgroup.map_top (mapGL ℝ))) Δ0
    diamondOp ((w + 12 * n : ℕ) : ℤ) a (_root_.ModularForm.mcast hw (F.mul Δn)) =
      _root_.ModularForm.mcast hw ((diamondOp (w : ℤ) a F).mul Δn) := by
  intro Δ0 Δn
  obtain ⟨γ, hγ⟩ := exists_sl2z_lift_diagSL N a
  obtain ⟨hγ0, hγu⟩ := gamma0Map_lift_diagSL a hγ
  ext τ
  have hd1 := congrFun (coe_diamondOp ((w + 12 * n : ℕ) : ℤ) a ⟨γ, hγ0⟩ hγu
    (_root_.ModularForm.mcast hw (F.mul Δn))) τ
  have hd2 := congrFun (coe_diamondOp (w : ℤ) a ⟨γ, hγ0⟩ hγu F) τ
  have hΔ_sl : ((Δn : ℍ → ℂ) ∣[((12 * n : ℕ) : ℤ)] mapGL ℝ γ) = Δn := by
    change (Δ0 : ℍ → ℂ) ∣[((12 * n : ℕ) : ℤ)] mapGL ℝ γ = Δ0
    exact Δ0.slash_action_eq' (mapGL ℝ γ) ⟨γ, rfl⟩
  have hmul_sl : (((F.mul Δn : _root_.ModularForm _ _) : ℍ → ℂ) ∣[(w : ℤ) + ((12 * n : ℕ) : ℤ)]
        mapGL ℝ γ) =
      ((F : ℍ → ℂ) ∣[(w : ℤ)] mapGL ℝ γ) * ((Δn : ℍ → ℂ) ∣[((12 * n : ℕ) : ℤ)] mapGL ℝ γ) := by
    simpa using _root_.ModularForm.mul_slash (w : ℤ) ((12 * n : ℕ) : ℤ) (mapGL ℝ γ)
      (F : ℍ → ℂ) (Δn : ℍ → ℂ)
  have hmcast_sl := congrFun (coe_mcast_slash hw (F.mul Δn) (mapGL ℝ γ)) τ
  rw [hd1, hmcast_sl, hmul_sl, hΔ_sl]
  change ((F : ℍ → ℂ) ∣[(w : ℤ)] mapGL ℝ γ) τ * Δn τ = _
  rw [← hd2]
  rfl

/-- Periodic block size `m_per := 6 * vgMid.D`, so `2 * m_per = 12 * vgMid.D`. -/
def m_per (B : RLocCyclotomicBridge p hm hcop E) (pe : ℕ) [NeZero pe] : ℕ :=
  6 * (vgMid B (pe * m)).D

lemma m_per_pos (B : RLocCyclotomicBridge p hm hcop E) (pe : ℕ) [NeZero pe] :
    0 < m_per B pe :=
  mul_pos (by decide) (vgMid B (pe * m)).hD

/-- Base cusp weight form for residue index `r : Fin (m_per B pe)`, of odd weight `2 * r.1 + 13`. -/
def W_r (B : RLocCyclotomicBridge p hm hcop E)
    (hcase : (p ∣ pe ∧ (p = 2 → 4 ∣ pe)) ∨ 3 ≤ m) (r : Fin (m_per B pe)) :
    BaseCuspWeightForm B pe (2 * r.1 + 13) :=
  mkBaseCuspWeightForm_all B hcase (by rw [Nat.odd_iff]; omega) (by omega)

/-- Shifted cusp weight form `W_r * Δ^{D * q}` of weight `(2 * r.1 + 13) + 12 * (D * q)`. -/
def W_qr (B : RLocCyclotomicBridge p hm hcop E)
    (hcase : (p ∣ pe ∧ (p = 2 → 4 ∣ pe)) ∨ 3 ≤ m) (q : ℕ) (r : Fin (m_per B pe)) :
    BaseCuspWeightForm B pe ((2 * r.1 + 13) + 12 * ((vgMid B (pe * m)).D * q)) :=
  let N := pe * m; let hmN : m ∣ N := dvd_mul_left m pe
  let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
  let D := (vgMid B N).D; let n := D * q; let W := W_r B hcase r; let w := 2 * r.1 + 13
  let Δ0 : _root_.ModularForm 𝒮ℒ ((12 * n : ℕ) : ℤ) := _root_.ModularForm.mcast (by push_cast; ring)
    (_root_.ModularForm.pow (_root_.CuspForm.discriminant : _root_.ModularForm 𝒮ℒ 12) n)
  let Δn : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) ((12 * n : ℕ) : ℤ) :=
    _root_.ModularForm.restrict ((Subgroup.map_mono le_top).trans_eq (Subgroup.map_top (mapGL ℝ))) Δ0
  let hw : (w : ℤ) + ((12 * n : ℕ) : ℤ) = ((w + 12 * n : ℕ) : ℤ) := by push_cast; ring
  let F' : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) ((w + 12 * n : ℕ) : ℤ) :=
    _root_.ModularForm.mcast hw (W.F.mul Δn)
  have hFτ_val (τ : ℍ) : F' τ = W.F τ * (_root_.ModularForm.discriminant τ) ^ n := by
    change ((_root_.ModularForm.mcast hw (W.F.mul Δn) : _root_.ModularForm _ _) : ℍ → ℂ) τ = _
    rw [_root_.ModularForm.coe_mcast]; change W.F τ * (Δn : ℍ → ℂ) τ = _
    have hΔn_τ : (Δn : ℍ → ℂ) τ = (_root_.ModularForm.discriminant τ) ^ n := by
      change (Δ0 : ℍ → ℂ) τ = _
      rw [_root_.ModularForm.coe_mcast, _root_.ModularForm.coe_pow, Pi.pow_apply]
      exact congrArg (· ^ n) (congrFun _root_.CuspForm.coe_discriminant τ)
    rw [hΔn_τ]
  have hF'0 : F' ≠ 0 := fun h0 ↦ W.hF0 <| _root_.ModularForm.ext fun τ ↦ by
    have hτ := congrFun (congrArg DFunLike.coe h0) τ; rw [hFτ_val τ] at hτ
    exact (mul_eq_zero.mp hτ).resolve_right (pow_ne_zero n (_root_.ModularForm.discriminant_ne_zero τ))
  have hF'_q : ∀ k : ℕ, (qExpansion 1 F').coeff k ∈ Subfield.closure {z : ℂ | z ^ m = 1} :=
    mul_qExpansion_mem_closure hw W.F W.hF_q Δn (discriminantPow_mcast_qExpansion_int n)
  have hΔ_int (L : ℕ) [NeZero L] (R : Subring ℂ) :
      Δn ∈ integralAtCusps R ((Gamma1 N).map (mapGL ℝ)) ((12 * n : ℕ) : ℤ) :=
    eq_SL2Z_mem_integralAtCusps (R := R) Δn Δ0 rfl (discriminantPow_mcast_qExpansion_int n)
  have hF'_int : ∀ (L : ℕ) [NeZero L] (hmL : m ∣ L), 12 * p * (p - 1) ∣ L →
      ∀ (C : CuspLocalLiftBridge B hmL),
      F' ∈ integralAtCusps C.rNToComplex.range ((Gamma1 N).map (mapGL ℝ)) ((w + 12 * n : ℕ) : ℤ) :=
    fun L _ hmL hLp C ↦ (mcast_mem_integralAtCusps_iff hw _).mpr
      (mul_mem_integralAtCusps (W.hF_int L hmL hLp C) (hΔ_int L _))
  have hdia (a : (ZMod N)ˣ) :
      diamondOp ((w + 12 * n : ℕ) : ℤ) a F' =
        _root_.ModularForm.mcast hw ((diamondOp (w : ℤ) a W.F).mul Δn) :=
    diamondOp_mul_discriminantPow hw W.F a
  have hF'a_q : ∀ (a : (ZMod N)ˣ) (k : ℕ),
      (qExpansion 1 (diamondOp ((w + 12 * n : ℕ) : ℤ) a F')).coeff k ∈
        Subfield.closure {z : ℂ | z ^ m = 1} := fun a ↦ by
    rw [hdia a]
    exact mul_qExpansion_mem_closure hw _ (W.hFa_q a) Δn (discriminantPow_mcast_qExpansion_int n)
  have hF'a_int : ∀ (a : (ZMod N)ˣ) (L : ℕ) [NeZero L] (hmL : m ∣ L),
      12 * p * (p - 1) ∣ L → ∀ (C : CuspLocalLiftBridge B hmL),
      diamondOp ((w + 12 * n : ℕ) : ℤ) a F' ∈
        integralAtCusps C.rNToComplex.range ((Gamma1 N).map (mapGL ℝ)) ((w + 12 * n : ℕ) : ℤ) :=
    fun a L _ hmL hLp C ↦ by
      rw [hdia a]
      exact (mcast_mem_integralAtCusps_iff hw _).mpr
        (mul_mem_integralAtCusps (W.hFa_int a L hmL hLp C) (hΔ_int L _))
  have haFin' : W.aFin.1 = mfPow12DivDelta hmN (w + 12 * n) F' hF'_q := by
    apply Subtype.ext; apply Subtype.ext
    let F1 : MeromorphicFunction ((_root_.CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient :=
      W.aFin.1.1.1
    let F2 : MeromorphicFunction ((_root_.CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient :=
      (mfPow12DivDelta hmN (w + 12 * n) F' hF'_q).1.1
    change F1 = F2
    refine DFunLike.coe_injective <| F1.continuous.ext_on
      Subgroup.CompactifiedQuotient.dense_range_ofQuotient F2.continuous ?_
    rintro _ ⟨z, rfl⟩
    induction z using Quotient.inductionOn with | h τ =>
    have h1 : F1 (ofQuotient (Quotient.mk _ τ)) =
        (((W.F τ ^ 12 * (_root_.ModularForm.discriminant τ) ^ (-(w : ℤ))) : ℂ) : OnePoint ℂ) := by
      dsimp only [F1]; rw [W.haFin, coe_mfPow12DivDelta, IsWeakForm.meromorphicFunction_ofQuotient_mk]
      simp only [Pi.mul_apply, _root_.ModularForm.coe_mcast, _root_.ModularForm.coe_pow, Pi.pow_apply]; rfl
    have h2 : F2 (ofQuotient (Quotient.mk _ τ)) =
        (((F' τ ^ 12 * (_root_.ModularForm.discriminant τ) ^ (-((w + 12 * n : ℕ) : ℤ))) : ℂ) :
          OnePoint ℂ) := by
      dsimp only [F2]; rw [coe_mfPow12DivDelta, IsWeakForm.meromorphicFunction_ofQuotient_mk]
      simp only [Pi.mul_apply, _root_.ModularForm.coe_mcast, _root_.ModularForm.coe_pow, Pi.pow_apply]
    rw [h1, h2, OnePoint.coe_eq_coe]
    have hΔτ : _root_.ModularForm.discriminant τ ≠ 0 := _root_.ModularForm.discriminant_ne_zero τ
    have hzadd : (-((w + 12 * n : ℕ) : ℤ)) = -(w : ℤ) + -((12 * n : ℕ) : ℤ) := by push_cast; ring
    rw [hFτ_val τ, mul_pow, ← pow_mul, hzadd, zpow_add₀ hΔτ, zpow_neg, zpow_neg, zpow_natCast,
      zpow_natCast]
    calc W.F τ ^ 12 * _root_.ModularForm.discriminant τ ^ (-(w : ℤ))
        = W.F τ ^ 12 * _root_.ModularForm.discriminant τ ^ (-(w : ℤ)) *
            (_root_.ModularForm.discriminant τ ^ (n * 12) * (_root_.ModularForm.discriminant τ ^ (12 * n))⁻¹) := by
          rw [mul_comm n 12, mul_inv_cancel₀ (pow_ne_zero _ hΔτ), mul_one]
      _ = (W.F τ ^ 12 * _root_.ModularForm.discriminant τ ^ (n * 12)) *
            ((_root_.ModularForm.discriminant τ ^ w)⁻¹ * (_root_.ModularForm.discriminant τ ^ (12 * n))⁻¹) := by
          rw [zpow_neg, zpow_natCast]; ring
  let jInvInf : projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN) :=
    ((jUnit hmN)⁻¹).integralClosureAdjoinGen B.RLoc
  let aInf' : projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN) := W.aInf * jInvInf ^ (12 * n)
  have haInf' : aInf'.1 = mfPow12DivE4 hmN (w + 12 * n) F' hF'_q := by
    have hj : (jInvInf.1 : LOneK N m hmN) = (((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ) : LOneK N m hmN) :=
      Units.coe_integralClosureAdjoinGen (jUnit hmN)⁻¹
    have hj_pow : ((jUnit hmN : (LOneK N m hmN)ˣ) : LOneK N m hmN) ^ (w + 12 * n) =
        ((jUnit hmN : (LOneK N m hmN)ˣ) : LOneK N m hmN) ^ w *
          ((jUnit hmN : (LOneK N m hmN)ˣ) : LOneK N m hmN) ^ (12 * n) := pow_add _ w (12 * n)
    have hj_inv_pow : (((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ) : LOneK N m hmN) ^ (12 * n) =
        (((jUnit hmN : (LOneK N m hmN)ˣ) : LOneK N m hmN) ^ (12 * n))⁻¹ := by
      rw [Units.val_inv_eq_inv_val, inv_pow]
    change (W.aInf.1 : LOneK N m hmN) * (jInvInf.1 : LOneK N m hmN) ^ (12 * n) = mfPow12DivE4 hmN (w + 12 * n) F' hF'_q
    rw [hj, hj_inv_pow, W.haInf, mfPow12DivE4, mfPow12DivE4, ← W.haFin, ← haFin', hj_pow, div_eq_mul_inv,
      div_eq_mul_inv, mul_inv]; ring
  ⟨F', hF'0, hF'_q, hF'_int, hF'a_q, hF'a_int, W.aFin, haFin', aInf', haInf'⟩
lemma W_qr_aFin (B : RLocCyclotomicBridge p hm hcop E)
    (hcase : (p ∣ pe ∧ (p = 2 → 4 ∣ pe)) ∨ 3 ≤ m) (q : ℕ) (r : Fin (m_per B pe)) :
    (W_qr B hcase q r).aFin = (W_r B hcase r).aFin := rfl

lemma W_qr_aInf (B : RLocCyclotomicBridge p hm hcop E)
    (hcase : (p ∣ pe ∧ (p = 2 → 4 ∣ pe)) ∨ 3 ≤ m) (q : ℕ) (r : Fin (m_per B pe)) :
    let hmN := dvd_mul_left m pe
    ((W_qr B hcase q r).aInf : LOneK (pe * m) m hmN) =
      ((W_r B hcase r).aInf : LOneK (pe * m) m hmN) *
        ((((jUnit (N := pe * m) hmN)⁻¹ : _) : LOneK (pe * m) m hmN) ^
          (12 * ((vgMid B (pe * m)).D * q))) := by
  let hmN := dvd_mul_left m pe
  let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
  change ((W_r B hcase r).aInf.1 : LOneK (pe * m) m hmN) *
      (((((jUnit (N := pe * m) hmN)⁻¹).integralClosureAdjoinGen B.RLoc).1 :
        LOneK (pe * m) m hmN)) ^ (12 * ((vgMid B (pe * m)).D * q)) = _
  rw [Units.coe_integralClosureAdjoinGen (jUnit hmN)⁻¹]

lemma W_qr_F (B : RLocCyclotomicBridge p hm hcop E)
    (hcase : (p ∣ pe ∧ (p = 2 → 4 ∣ pe)) ∨ 3 ≤ m) (q : ℕ) (r : Fin (m_per B pe)) (τ : ℍ) :
    (W_qr B hcase q r).F τ =
      (W_r B hcase r).F τ * _root_.ModularForm.discriminant τ ^ ((vgMid B (pe * m)).D * q) := by
  let n := (vgMid B (pe * m)).D * q
  let w := 2 * r.1 + 13
  let hw : (w : ℤ) + ((12 * n : ℕ) : ℤ) = ((w + 12 * n : ℕ) : ℤ) := by push_cast; ring
  let hwΔ : (n : ℤ) * 12 = ((12 * n : ℕ) : ℤ) := by push_cast; ring
  let Δ0 : _root_.ModularForm 𝒮ℒ ((12 * n : ℕ) : ℤ) :=
    _root_.ModularForm.mcast hwΔ
      (_root_.ModularForm.pow (_root_.CuspForm.discriminant : _root_.ModularForm 𝒮ℒ 12) n)
  let Δn : _root_.ModularForm ((Gamma1 (pe * m)).map (mapGL ℝ)) ((12 * n : ℕ) : ℤ) :=
    _root_.ModularForm.restrict ((Subgroup.map_mono le_top).trans_eq (Subgroup.map_top (mapGL ℝ))) Δ0
  change ((_root_.ModularForm.mcast hw ((W_r B hcase r).F.mul Δn) : _root_.ModularForm _ _) :
      ℍ → ℂ) τ = _
  rw [_root_.ModularForm.coe_mcast]; change (W_r B hcase r).F τ * (Δn : ℍ → ℂ) τ = _
  change (W_r B hcase r).F τ * (Δ0 : ℍ → ℂ) τ = _
  rw [_root_.ModularForm.coe_mcast, _root_.ModularForm.coe_pow, Pi.pow_apply]
  exact congrArg (fun z : ℂ ↦ (W_r B hcase r).F τ * z ^ n)
    (congrFun _root_.CuspForm.coe_discriminant τ)

end PeriodShiftForms

section PeriodModulesAndEquivs

attribute [local instance] trivMulActionFinTwo

variable {p pe m : ℕ} [Fact p.Prime] [NeZero pe] [NeZero m] {hm : 0 < m}
  {hcop : Nat.Coprime m p} {E : UnramifiedCyclotomicExt p ℤ_[p] m}

/-- Helper selecting `W_qr` at index `(k / 2)`. -/
def W_half (B : RLocCyclotomicBridge p hm hcop E)
    (hcase : (p ∣ pe ∧ (p = 2 → 4 ∣ pe)) ∨ 3 ≤ m) (k : ℕ) :
    BaseCuspWeightForm B pe
      ((2 * ((k / 2) % m_per B pe) + 13) + 12 * ((vgMid B (pe * m)).D * ((k / 2) / m_per B pe))) :=
  W_qr B hcase ((k / 2) / m_per B pe) ⟨(k / 2) % m_per B pe, Nat.mod_lt _ (m_per_pos B pe)⟩

lemma weight_half_eq_add_twelve (B : RLocCyclotomicBridge p hm hcop E) {k : ℕ} (hk : k % 2 = 1) :
    (2 * ((k / 2) % m_per B pe) + 13) + 12 * ((vgMid B (pe * m)).D * ((k / 2) / m_per B pe)) =
      k + 12 := by
  have hm_eq : 2 * m_per B pe = 12 * (vgMid B (pe * m)).D := by dsimp [m_per]; ring
  have hdiv := Nat.div_add_mod (k / 2) (m_per B pe)
  have h2k : 2 * (k / 2) + 1 = k := by omega
  calc (2 * ((k / 2) % m_per B pe) + 13) + 12 * ((vgMid B (pe * m)).D * ((k / 2) / m_per B pe))
      = 2 * ((k / 2) % m_per B pe) + (12 * (vgMid B (pe * m)).D) * ((k / 2) / m_per B pe) + 13 := by ring
    _ = 2 * (m_per B pe * ((k / 2) / m_per B pe) + (k / 2) % m_per B pe) + 1 + 12 := by
          rw [← hm_eq]; ring
    _ = 2 * (k / 2) + 1 + 12 := by rw [hdiv]
    _ = k + 12 := by rw [h2k]

/-- Global-section space `A_loc k := Γ(ℰ₀ (W_half (k)), ⊤)` on `yMid`. -/
abbrev A_loc (B : RLocCyclotomicBridge p hm hcop E)
    (hcase : (p ∣ pe ∧ (p = 2 → 4 ∣ pe)) ∨ 3 ≤ m) (k : ℕ) : Type :=
  Γ(ℰ₀ B (W_half B hcase k), ⊤)

/-- `(ZMod (pe * m))ˣ`-representation on `A_loc B hcase k`. -/
def ρA_loc (B : RLocCyclotomicBridge p hm hcop E)
    (hcase : (p ∣ pe ∧ (p = 2 → 4 ∣ pe)) ∨ 3 ≤ m) (k : ℕ) :
    (ZMod (pe * m))ˣ →* Module.End Γ(yMid B (dvd_mul_left m pe), ⊤) (A_loc B hcase k) :=
  sectionsAction ⊤ (ρℰ₀ B (W_half B hcase k))

private lemma W_half_indices (B : RLocCyclotomicBridge p hm hcop E) (q : ℕ) (r : Fin (m_per B pe)) :
    let k := 2 * (m_per B pe * q + r.1) + 1
    k / 2 / m_per B pe = q ∧
      (⟨k / 2 % m_per B pe, Nat.mod_lt _ (m_per_pos B pe)⟩ : Fin (m_per B pe)) = r := by
  intro k
  have hk2 : k / 2 = m_per B pe * q + r.1 := by dsimp [k]; omega
  refine ⟨by rw [hk2, Nat.mul_add_div (m_per_pos B pe), Nat.div_eq_of_lt r.2, add_zero], Fin.ext ?_⟩
  simp only [hk2, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]

lemma W_half_eq_W_qr (B : RLocCyclotomicBridge p hm hcop E)
    (hcase : (p ∣ pe ∧ (p = 2 → 4 ∣ pe)) ∨ 3 ≤ m) (q : ℕ) (r : Fin (m_per B pe)) :
    HEq (W_half B hcase (2 * (m_per B pe * q + r.1) + 1)) (W_qr B hcase q r) := by
  obtain ⟨hdiv, hfin⟩ := W_half_indices B q r
  have hc {q₁ q₂ : ℕ} {r₁ r₂ : Fin (m_per B pe)} (hq : q₁ = q₂) (hr : r₁ = r₂) :
      HEq (W_qr B hcase q₁ r₁) (W_qr B hcase q₂ r₂) := by subst hq; subst hr; rfl
  exact hc hdiv hfin

private lemma sectionsIsoLinearEquiv_eqToIso_equivariant {X : Scheme.{0}} {G : Type*} [Monoid G]
    {M N : X.Modules} (h : M = N) (ρM : G →* CategoryTheory.End M)
    (ρN : G →* CategoryTheory.End N) (hρ : HEq ρM ρN) :
    IsEquivariant (sectionsAction ⊤ ρM) (sectionsAction ⊤ ρN)
      (sectionsIsoLinearEquiv (eqToIso h)).toLinearMap := by
  subst h; cases hρ; intro g; ext s; rfl

lemma baseCusp_eq {B : RLocCyclotomicBridge p hm hcop E} {pe : ℕ} [NeZero pe]
    {w₁ w₂ : ℕ} (hw : w₁ = w₂) (W₁ : BaseCuspWeightForm B pe w₁) (W₂ : BaseCuspWeightForm B pe w₂)
    (hW : HEq W₁ W₂) :
    ℰ₀ B W₁ = ℰ₀ B W₂ ∧ HEq (ρℰ₀ B W₁) (ρℰ₀ B W₂) := by
  subst hw; cases hW; exact ⟨rfl, HEq.rfl⟩

lemma W_half_wt_eq (B : RLocCyclotomicBridge p hm hcop E) (q : ℕ) (r : Fin (m_per B pe)) :
    let k := 2 * (m_per B pe * q + r.1) + 1
    (2 * ((k / 2) % m_per B pe) + 13) + 12 * ((vgMid B (pe * m)).D * ((k / 2) / m_per B pe)) =
      (2 * r.1 + 13) + 12 * ((vgMid B (pe * m)).D * q) := by
  dsimp only; obtain ⟨h1, h2⟩ := W_half_indices B q r
  have h2' : (2 * (m_per B pe * q + r.1) + 1) / 2 % m_per B pe = r.1 := congrArg Fin.val h2
  rw [h1, h2']

def A_loc_shiftEquiv (B : RLocCyclotomicBridge p hm hcop E)
    (hcase : (p ∣ pe ∧ (p = 2 → 4 ∣ pe)) ∨ 3 ≤ m) (q : ℕ) (r : Fin (m_per B pe)) :
    A_loc B hcase (2 * (m_per B pe * q + r.1) + 1) ≃ₗ[Γ(yMid B (dvd_mul_left m pe), ⊤)]
      Γ(ℰ₀ B (W_qr B hcase q r), ⊤) :=
  sectionsIsoLinearEquiv (eqToIso
    (baseCusp_eq (W_half_wt_eq B q r) _ _ (W_half_eq_W_qr B hcase q r)).1)

private lemma A_loc_shiftEquiv_equivariant (B : RLocCyclotomicBridge p hm hcop E)
    (hcase : (p ∣ pe ∧ (p = 2 → 4 ∣ pe)) ∨ 3 ≤ m) (q : ℕ) (r : Fin (m_per B pe)) :
    IsEquivariant (ρA_loc B hcase (2 * (m_per B pe * q + r.1) + 1))
      (sectionsAction ⊤ (ρℰ₀ B (W_qr B hcase q r)))
      (A_loc_shiftEquiv B hcase q r).toLinearMap :=
  sectionsIsoLinearEquiv_eqToIso_equivariant _ _ _
    (baseCusp_eq (W_half_wt_eq B q r) _ _ (W_half_eq_W_qr B hcase q r)).2

/-- `Γ(yMid, ⊤)`-linear equivalence `A_loc (2 * (m_per * q + r) + 1) ≃ₗ Γ(ℒ_mid^{⊗ q} ⊗ ℰ₀ (W_r r), ⊤)`. -/
def eA_loc (B : RLocCyclotomicBridge p hm hcop E)
    (hcase : (p ∣ pe ∧ (p = 2 → 4 ∣ pe)) ∨ 3 ≤ m) (q : ℕ) (r : Fin (m_per B pe)) :
    A_loc B hcase (2 * (m_per B pe * q + r.1) + 1) ≃ₗ[Γ(yMid B (dvd_mul_left m pe), ⊤)]
      Γ((TauCeti.tensorPow (ℒ_mid B (dvd_mul_left m pe)) q).obj ⊗ ℰ₀ B (W_r B hcase r), ⊤) :=
  (A_loc_shiftEquiv B hcase q r).trans
    (tensorPowℒMidℰ₀Equiv B (W_r B hcase r) (W_qr B hcase q r)
      (W_qr_aFin B hcase q r) (W_qr_aInf B hcase q r))

private lemma isEquivariant_trans {R G A B C : Type*} [CommRing R] [Monoid G]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    {ρA : G →* Module.End R A} {ρB : G →* Module.End R B} {ρC : G →* Module.End R C}
    {e₁ : A ≃ₗ[R] B} {e₂ : B ≃ₗ[R] C}
    (h₁ : IsEquivariant ρA ρB e₁.toLinearMap) (h₂ : IsEquivariant ρB ρC e₂.toLinearMap) :
    IsEquivariant ρA ρC (e₁.trans e₂).toLinearMap := by
  intro g; ext x; change e₂ (e₁ (ρA g x)) = ρC g (e₂ (e₁ x))
  have hx : e₁ (ρA g x) = ρB g (e₁ x) := LinearMap.congr_fun (h₁ g) x
  rw [hx]; exact LinearMap.congr_fun (h₂ g) (e₁ x)
lemma heA_loc (B : RLocCyclotomicBridge p hm hcop E)
    (hcase : (p ∣ pe ∧ (p = 2 → 4 ∣ pe)) ∨ 3 ≤ m) (q : ℕ) (r : Fin (m_per B pe)) :
    IsEquivariant (ρA_loc B hcase (2 * (m_per B pe * q + r.1) + 1))
      (sectionsAction ⊤ (tensorLeftAction
        (TauCeti.tensorPow (ℒ_mid B (dvd_mul_left m pe)) q).obj (ρℰ₀ B (W_r B hcase r))))
      (eA_loc B hcase q r).toLinearMap :=
  isEquivariant_trans (A_loc_shiftEquiv_equivariant B hcase q r)
    (tensorPowℒMidℰ₀Equiv_equivariant B (W_r B hcase r) (W_qr B hcase q r)
      (W_qr_aFin B hcase q r) (W_qr_aInf B hcase q r) (W_qr_F B hcase q r))

end PeriodModulesAndEquivs

end Lib.HilbertModularForms.Silliman.DegreeOne
