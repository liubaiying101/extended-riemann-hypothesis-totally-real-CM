module

public import Lib.HilbertModularForms.Geometry.Engine.RatHMFClauses12
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesMorphLoc
public import Lib.HilbertModularForms.Silliman.DegreeOne.Root12ModularForm
public import Lib.HilbertModularForms.Silliman.DegreeOne.Root12QExp
import Lib.HilbertModularForms.Geometry.Engine.RatModularCurveEngine
import Lib.HilbertModularForms.Silliman.DegreeOne.ModularBaseFormCoprimeUnit
import Mathlib.Tactic.Ext
import Mathlib.Tactic.TypeStar

/-!
# `B.RLoc`-Level `q`-Expansion & Constant-Term Bridge for `A_loc` (`g = 1`)

Packages the `B.RLoc`-linear `q`-expansion map `qExpLoc : Γ(ℰ₀ B W, ⊤) →ₗ[B.RLoc] QExpansion ℚ B.RLoc`
(using the canonical `Γ(yMid, ⊤) ≃+* B.RLoc` identification) and verifies:
1. Canonical `ℂ`-specialization equals `qExp ratDefaultPolData w (ratFunToAdelic w 𝔫 (secToModForm s))`.
2. Diamond equivariance of `secToModForm` (`secToModForm (ρℰ₀ a s) = diamondOp w a (secToModForm s)`).
3. Classical cusp constant term `Tendsto ((secToModForm s) ∣[w] z.rep) atImInfty (𝓝 (rLocToComplex B (res_loc s z)))`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CongruenceSubgroup Filter Matrix.SpecialLinearGroup ModularForm
  NumberField TauCeti UpperHalfPlane
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped MatrixGroups ModularForm nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section QExpLoc

attribute [local instance] trivMulActionFinTwo

variable {p pe m : ℕ} [Fact p.Prime] [NeZero pe] [NeZero m] {hm : 0 < m}
  {hcop : Nat.Coprime m p} {E : UnramifiedCyclotomicExt p ℤ_[p] m}

/-- Canonical injective complex embedding `B.RLoc →+* ℂ`. -/
def rLocToComplex (B : RLocCyclotomicBridge p hm hcop E) : B.RLoc →+* ℂ :=
  (cyclotomicFieldToComplex m).comp B.toCyclotomicField

theorem rLocToComplex_injective (B : RLocCyclotomicBridge p hm hcop E) :
    Function.Injective (rLocToComplex B) :=
  (cyclotomicFieldToComplex m).injective.comp B.toCyclotomicField_injective

/-- Classical `Γ₁(pe * m)` modular form associated to a global section of `ℰ₀ B W`. -/
def secToModForm (B : RLocCyclotomicBridge p hm hcop E) {w : ℕ} (W : BaseCuspWeightForm B pe w) :
    Γ(ℰ₀ B W, ⊤) →+ _root_.ModularForm ((Gamma1 (pe * m)).map (mapGL ℝ)) (w : ℤ) :=
  (root12ToModularForm B W).comp (ℰ₀_globalEquiv B W).toAddMonoidHom

theorem secToModForm_smul (B : RLocCyclotomicBridge p hm hcop E) (hcop_pe : Nat.Coprime m pe)
    {w : ℕ} (W : BaseCuspWeightForm B pe w)
    (r : Γ(yMid B (dvd_mul_left m pe), ⊤)) (s : Γ(ℰ₀ B W, ⊤)) :
    secToModForm B W (r • s) =
      rLocToComplex B (yMidGlobalSectionsEquiv B hcop_pe r) • secToModForm B W s :=
  root12ToModularForm_smul B W (yMidGlobalSectionsEquiv B hcop_pe r)
    (ℰ₀_globalEquiv B W s) (ℰ₀_globalEquiv B W (r • s))
    (ℰ₀_globalEquiv_smul B hcop_pe W r s)

theorem secToModForm_diamond (B : RLocCyclotomicBridge p hm hcop E) {w : ℕ}
    (W : BaseCuspWeightForm B pe w) (a : (ZMod (pe * m))ˣ) (s : Γ(ℰ₀ B W, ⊤)) :
    secToModForm B W ((ρℰ₀ B W a).asHom.app ⊤ s) =
      diamondOp (w : ℤ) a (secToModForm B W s) :=
  root12ToModularForm_diamond B W a s

/-- Convert a formal power series `P : PowerSeries R` to a rational `QExpansion ℚ R`. -/
def powerSeriesToQExp {R : Type*} [CommRing R] : PowerSeries R →ₗ[R] QExpansion ℚ R where
  toFun P := (fun 𝔪 ↦ P.coeff (Ideal.absNorm 𝔪.1), fun _ ↦ P.coeff 0)
  map_add' P Q := Prod.ext (funext fun 𝔪 ↦ map_add (PowerSeries.coeff (Ideal.absNorm 𝔪.1)) P Q)
    (funext fun _ ↦ map_add (PowerSeries.coeff 0) P Q)
  map_smul' r P := Prod.ext (funext fun 𝔪 ↦ by
      simp only [RingHom.id_apply, PowerSeries.coeff_smul, smul_eq_mul]; rfl)
    (funext fun _ ↦ by
      simp only [RingHom.id_apply, PowerSeries.coeff_smul, smul_eq_mul]; rfl)

theorem map_powerSeriesToQExp {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (P : PowerSeries R) :
    QExpansion.map f (powerSeriesToQExp P) = powerSeriesToQExp (P.map f) :=
  Prod.ext (funext fun 𝔪 ↦ (PowerSeries.coeff_map f (Ideal.absNorm 𝔪.1) P).symm)
    (funext fun _ ↦ (PowerSeries.coeff_map f 0 P).symm)

theorem powerSeriesToQExp_qExpansion {k : ℤ} {𝔫 : (Ideal (𝓞 ℚ))⁰}
    (Fcl : _root_.ModularForm ((Gamma1 (Ideal.absNorm 𝔫.1)).map (mapGL ℝ)) k) :
    powerSeriesToQExp (UpperHalfPlane.qExpansion 1 Fcl) =
      qExp ratDefaultPolData k (ratFunToAdelic k 𝔫 Fcl) := by
  have hpair := rat_qExp_of_classical Fcl
  refine Prod.ext (funext fun 𝔪 ↦ (hpair.2 𝔪).symm) (funext fun cl ↦ ?_)
  rw [@Subsingleton.elim _ subsingleton_narrowClassGroup_rat cl 1]
  exact hpair.1.symm

/-- `B.RLoc`-valued `q`-expansion power series of a global section of `ℰ₀ B W`. -/
def secToPowerSeries {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) {w : ℕ} (hw_odd : Odd w) (hw13 : 13 ≤ w)
    (W : BaseCuspWeightForm B pe w) (s : Γ(ℰ₀ B W, ⊤)) : PowerSeries B.RLoc :=
  let U₁ := (exists_cuspUnitFormAt_all B hw_odd hw13 (1 : SL(2, ℤ)) (by simp) (Or.inl hpe)).some
  (root12ToModularForm_qExpansion_one_coeff B C hcop_pe W U₁.1 (U₁.2 rfl)
    (ℰ₀_globalEquiv B W s)).choose

theorem secToPowerSeries_map {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) {w : ℕ} (hw_odd : Odd w) (hw13 : 13 ≤ w)
    (W : BaseCuspWeightForm B pe w) (s : Γ(ℰ₀ B W, ⊤)) :
    (secToPowerSeries C hcop_pe hpe hw_odd hw13 W s).map (rLocToComplex B) =
      UpperHalfPlane.qExpansion 1 (secToModForm B W s) :=
  let U₁ := (exists_cuspUnitFormAt_all B hw_odd hw13 (1 : SL(2, ℤ)) (by simp) (Or.inl hpe)).some
  (root12ToModularForm_qExpansion_one_coeff B C hcop_pe W U₁.1 (U₁.2 rfl)
    (ℰ₀_globalEquiv B W s)).choose_spec

theorem secToPowerSeries_add {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) {w : ℕ} (hw_odd : Odd w) (hw13 : 13 ≤ w)
    (W : BaseCuspWeightForm B pe w) (s₁ s₂ : Γ(ℰ₀ B W, ⊤)) :
    secToPowerSeries C hcop_pe hpe hw_odd hw13 W (s₁ + s₂) =
      secToPowerSeries C hcop_pe hpe hw_odd hw13 W s₁ +
        secToPowerSeries C hcop_pe hpe hw_odd hw13 W s₂ := by
  ext n
  apply rLocToComplex_injective B
  have h1 := congrArg (PowerSeries.coeff n) (secToPowerSeries_map C hcop_pe hpe hw_odd hw13 W s₁)
  have h2 := congrArg (PowerSeries.coeff n) (secToPowerSeries_map C hcop_pe hpe hw_odd hw13 W s₂)
  have h12 := congrArg (PowerSeries.coeff n)
    (secToPowerSeries_map C hcop_pe hpe hw_odd hw13 W (s₁ + s₂))
  simp only [PowerSeries.coeff_map, map_add] at h1 h2 h12 ⊢
  rw [h12, h1, h2, FunLike.coe_add,
    _root_.ModularForm.qExpansion_add one_pos (one_mem_strictPeriods_Gamma1_map (pe * m)), map_add]

theorem secToPowerSeries_smul {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) {w : ℕ} (hw_odd : Odd w) (hw13 : 13 ≤ w)
    (W : BaseCuspWeightForm B pe w)
    (r : Γ(yMid B (dvd_mul_left m pe), ⊤)) (s : Γ(ℰ₀ B W, ⊤)) :
    secToPowerSeries C hcop_pe hpe hw_odd hw13 W (r • s) =
      yMidGlobalSectionsEquiv B hcop_pe r •
        secToPowerSeries C hcop_pe hpe hw_odd hw13 W s := by
  ext n
  apply rLocToComplex_injective B
  have h1 := congrArg (PowerSeries.coeff n) (secToPowerSeries_map C hcop_pe hpe hw_odd hw13 W s)
  have hr := congrArg (PowerSeries.coeff n) (secToPowerSeries_map C hcop_pe hpe hw_odd hw13 W (r • s))
  simp only [PowerSeries.coeff_map, PowerSeries.coeff_smul, smul_eq_mul, map_mul] at h1 hr ⊢
  rw [hr, h1, secToModForm_smul B hcop_pe W r s, FunLike.coe_smul,
    _root_.ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_Gamma1_map (pe * m)),
    PowerSeries.coeff_smul, smul_eq_mul]

/-- Semilinear `q`-expansion map `Γ(ℰ₀ B W, ⊤) →ₛₗ[yMidGlobalSectionsEquiv] QExpansion ℚ B.RLoc`. -/
def secToQExp {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) {w : ℕ} (hw_odd : Odd w) (hw13 : 13 ≤ w)
    (W : BaseCuspWeightForm B pe w) :
    Γ(ℰ₀ B W, ⊤) →ₛₗ[(yMidGlobalSectionsEquiv B hcop_pe).toRingHom] QExpansion ℚ B.RLoc where
  toFun s := powerSeriesToQExp (secToPowerSeries C hcop_pe hpe hw_odd hw13 W s)
  map_add' s₁ s₂ := by
    rw [secToPowerSeries_add C hcop_pe hpe hw_odd hw13 W s₁ s₂, map_add]
  map_smul' r s := by
    rw [secToPowerSeries_smul C hcop_pe hpe hw_odd hw13 W r s, map_smul]
    rfl

theorem secToQExp_map_complex {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) {w : ℕ} (hw_odd : Odd w) (hw13 : 13 ≤ w)
    (W : BaseCuspWeightForm B pe w) (s : Γ(ℰ₀ B W, ⊤)) :
    QExpansion.map (rLocToComplex B) (secToQExp C hcop_pe hpe hw_odd hw13 W s) =
      powerSeriesToQExp (UpperHalfPlane.qExpansion 1 (secToModForm B W s)) := by
  change QExpansion.map (rLocToComplex B) (powerSeriesToQExp _) = _
  rw [map_powerSeriesToQExp, secToPowerSeries_map]

/-- Classical constant term of `secToModForm` at `z.rep` equals `rLocToComplex B (res_loc s z)`. -/
theorem secToModForm_res_loc_tendsto {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) (k : ℕ) (s : A_loc B (Or.inl hpe) k)
    (z : Gamma1CuspsUnram pe m) :
    Tendsto
      ((secToModForm B (W_half B (Or.inl hpe) k) s : ℍ → ℂ) ∣[
        (((2 * ((k / 2) % m_per B pe) + 13) +
          12 * ((vgMid B (pe * m)).D * ((k / 2) / m_per B pe)) : ℕ) : ℤ)] z.rep)
      UpperHalfPlane.atImInfty
      (nhds (rLocToComplex B (res_loc C hcop_pe hpe k s z))) := by
  let w := (2 * ((k / 2) % m_per B pe) + 13) +
    12 * ((vgMid B (pe * m)).D * ((k / 2) / m_per B pe))
  have hw_odd : Odd w :=
    ⟨(k / 2) % m_per B pe + 6 + 6 * ((vgMid B (pe * m)).D * ((k / 2) / m_per B pe)), by ring⟩
  have hw13 : 13 ≤ w := by omega
  rw [res_loc_apply C hcop_pe hpe k s z]
  exact root12ToModularForm_constTerm_slash B C hcop_pe z.rep z.hrep
    (W_half B (Or.inl hpe) k) (cuspUnitForm B hpe z w hw_odd hw13)
    (ℰ₀_globalEquiv B (W_half B (Or.inl hpe) k) s)

end QExpLoc

end Lib.HilbertModularForms.Silliman.DegreeOne
