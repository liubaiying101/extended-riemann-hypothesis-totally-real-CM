module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspUnramEval
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspUnramSep
public import Lib.HilbertModularForms.Silliman.DegreeOne.ModPCuspSepCompletion
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Lemma

/-!
# Mod-`𝔭` Cusp Separation and `G`-Invariant CRT (`g = 1`)

Chains `ModPCuspSepCompletionGOne` with `CuspUnramSepGOne` to show cusps in distinct
`Γ₁(pe * m)`-orbits are separated modulo `maximalIdeal B.RLoc` on `infinityChart B.RLoc (jUnit hmN)`.
Also lifts `gActionLOneK` to `(ZMod N)ˣ`-actions on `finiteChart`, `infinityChart`, and
`overlapChart`, computes `cuspEvalHom ... A (gActionInfChart a x) = cuspEvalHom ... (γ_a * A) x`,
and proves `(ZMod N)ˣ`-invariant CRT mod `maximalIdeal B.RLoc` separation between distinct cusp
orbits.
-/

@[expose] public section

noncomputable section

open CongruenceSubgroup IsLocalRing Matrix.SpecialLinearGroup MulOpposite NumberField
  Subgroup.CompactifiedQuotient TauCeti TauCeti.AlgebraicGeometry TauCeti.RiemannSurface Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped MatrixGroups nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section ModPCuspSep

variable {p : ℕ} [Fact p.Prime] {m : ℕ} [NeZero m] {hm : 0 < m} {hcop : Nat.Coprime m p}
  {E : UnramifiedCyclotomicExt p ℤ_[p] m}

theorem cuspOrbitOfSL2Z_Gamma1_eq_of_cuspEvalHom_residue_eq
    (B : RLocCyclotomicBridge p hm hcop E)
    {pe : ℕ} [NeZero pe] (C : CuspLocalLiftBridge B (dvd_mul_left m pe))
    (hN3 : 3 ≤ pe * m) (hcop_pe : Nat.Coprime m pe) (A₁ A₂ : SL(2, ℤ))
    (hA1 : (pe : ℤ) ∣ A₁ 1 0) (hA2 : (pe : ℤ) ∣ A₂ 1 0)
    (hres : ∀ x,
      IsLocalRing.residue B.RLoc (cuspEvalHom C hcop_pe A₁ hA1 x) =
        IsLocalRing.residue B.RLoc (cuspEvalHom C hcop_pe A₂ hA2 x)) :
    (Gamma1 (pe * m)).cuspOrbitOfSL2Z A₁ = (Gamma1 (pe * m)).cuspOrbitOfSL2Z A₂ :=
  cuspOrbitOfSL2Z_Gamma1_eq_of_cuspEvalHom_eq C hN3 hcop_pe A₁ A₂ hA1 hA2
    (cuspEvalHom_eq_of_residue_eq B C hcop_pe A₁ A₂ hA1 hA2 hres)

theorem gActionLOneK_fixes_rLocToLOneK (B : RLocCyclotomicBridge p hm hcop E)
    {N : ℕ} [NeZero N] (hmN : m ∣ N) (a : (ZMod N)ˣ) (r : B.RLoc) :
    gActionLOneK hmN a (rLocToLOneK B hmN r) = rLocToLOneK B hmN r := by
  have hc : ((cycFieldToLOneK hmN (B.toCyclotomicField r)).1 : modularFunctionField N) =
      modularFunctionFieldConst N (cycFieldToCycN hmN (B.toCyclotomicField r)) := rfl
  have hmem : modularFunctionFieldConst N (cycFieldToCycN hmN (B.toCyclotomicField r)) ∈
      LOneK N m hmN := by
    rw [← hc]
    exact (cycFieldToLOneK hmN (B.toCyclotomicField r)).2
  have hsub : rLocToLOneK B hmN r =
      ⟨modularFunctionFieldConst N (cycFieldToCycN hmN (B.toCyclotomicField r)), hmem⟩ :=
    Subtype.ext hc
  rw [hsub]
  exact gActionLOneK_fixes_const hmN a _ hmem

theorem gActionLOneK_fixes_jLOneK {N : ℕ} [NeZero N] (hmN : m ∣ N) (a : (ZMod N)ˣ) :
    gActionLOneK hmN a (jLOneK hmN) = jLOneK hmN :=
  gActionLOneK_fixes_levelOne hmN a
    ⟨ModularGroup.jMeromorphicFunction, ModularGroup.jMeromorphicFunction_mem_coeffSubfield ⊥⟩

theorem gActionLOneK_fixes_jUnit_inv {N : ℕ} [NeZero N] (hmN : m ∣ N) (a : (ZMod N)ˣ) :
    gActionLOneK hmN a (((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ).1) =
      (((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ).1) := by
  have h1 : jLOneK hmN * ((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ).1 = 1 := Units.mul_inv (jUnit hmN)
  have h2 := congrArg (gActionLOneK hmN a) h1
  rw [map_mul, map_one, gActionLOneK_fixes_jLOneK] at h2
  exact mul_left_cancel₀ (jLOneK_ne_zero hmN) (h2.trans h1.symm)

private lemma gActionLOneK_fixes_adjoin (B : RLocCyclotomicBridge p hm hcop E)
    {N : ℕ} [NeZero N] (hmN : m ∣ N) [Algebra B.RLoc (LOneK N m hmN)]
    (halg : algebraMap B.RLoc (LOneK N m hmN) = rLocToLOneK B hmN)
    (S : Set (LOneK N m hmN)) (hS : ∀ a : (ZMod N)ˣ, ∀ s ∈ S, gActionLOneK hmN a s = s)
    (a : (ZMod N)ˣ) {y : LOneK N m hmN} (hy : y ∈ Algebra.adjoin B.RLoc S) :
    gActionLOneK hmN a y = y := by
  induction hy using Algebra.adjoin_induction with
  | mem s hs => exact hS a s hs
  | algebraMap r => rw [halg]; exact gActionLOneK_fixes_rLocToLOneK B hmN a r
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

theorem gActionLOneK_mem_integralClosure (B : RLocCyclotomicBridge p hm hcop E)
    {N : ℕ} [NeZero N] (hmN : m ∣ N) [Algebra B.RLoc (LOneK N m hmN)]
    (halg : algebraMap B.RLoc (LOneK N m hmN) = rLocToLOneK B hmN)
    (S : Set (LOneK N m hmN)) (hS : ∀ a : (ZMod N)ˣ, ∀ s ∈ S, gActionLOneK hmN a s = s)
    (a : (ZMod N)ˣ) {x : LOneK N m hmN}
    (hx : x ∈ integralClosure (Algebra.adjoin B.RLoc S) (LOneK N m hmN)) :
    gActionLOneK hmN a x ∈ integralClosure (Algebra.adjoin B.RLoc S) (LOneK N m hmN) := by
  obtain ⟨P, hP_mon, hP_eval⟩ := hx
  refine ⟨P, hP_mon, ?_⟩
  have hcomp : (gActionLOneK hmN a).toRingHom.comp
      (algebraMap (Algebra.adjoin B.RLoc S) (LOneK N m hmN)) =
      algebraMap (Algebra.adjoin B.RLoc S) (LOneK N m hmN) :=
    RingHom.ext fun y ↦ gActionLOneK_fixes_adjoin B hmN halg S hS a y.2
  have h0 := congrArg (gActionLOneK hmN a).toRingHom hP_eval
  rw [map_zero, Polynomial.hom_eval₂, hcomp] at h0
  exact h0

/-- Lift of `gActionLOneK hmN a` to any chart `integralClosure (adjoin B.RLoc S) (LOneK N m hmN)`
whose generators `S` are fixed by `gActionLOneK hmN`. -/
def gActionIntegralEquiv_aux (B : RLocCyclotomicBridge p hm hcop E)
    {N : ℕ} [NeZero N] (hmN : m ∣ N) [Algebra B.RLoc (LOneK N m hmN)]
    (halg : algebraMap B.RLoc (LOneK N m hmN) = rLocToLOneK B hmN)
    (S : Set (LOneK N m hmN)) (hS : ∀ a : (ZMod N)ˣ, ∀ s ∈ S, gActionLOneK hmN a s = s)
    (a : (ZMod N)ˣ) :
    integralClosure (Algebra.adjoin B.RLoc S) (LOneK N m hmN) ≃ₐ[B.RLoc]
      integralClosure (Algebra.adjoin B.RLoc S) (LOneK N m hmN) where
  toFun x := ⟨gActionLOneK hmN a x.1, gActionLOneK_mem_integralClosure B hmN halg S hS a x.2⟩
  invFun x := ⟨gActionLOneK hmN a⁻¹ x.1, gActionLOneK_mem_integralClosure B hmN halg S hS a⁻¹ x.2⟩
  left_inv x := Subtype.ext <| by
    change gActionLOneK hmN a⁻¹ (gActionLOneK hmN a x.1) = x.1
    rw [← gActionLOneK_mul, mul_inv_cancel]
    exact (gActionLOneK hmN 1).injective (by
      have h := gActionLOneK_mul hmN 1 1 x.1
      rw [mul_one] at h; exact h.symm)
  right_inv x := Subtype.ext <| by
    change gActionLOneK hmN a (gActionLOneK hmN a⁻¹ x.1) = x.1
    rw [← gActionLOneK_mul, inv_mul_cancel]
    exact (gActionLOneK hmN 1).injective (by
      have h := gActionLOneK_mul hmN 1 1 x.1
      rw [mul_one] at h; exact h.symm)
  map_mul' x y := Subtype.ext (map_mul (gActionLOneK hmN a) x.1 y.1)
  map_add' x y := Subtype.ext (map_add (gActionLOneK hmN a) x.1 y.1)
  commutes' r := Subtype.ext (by
    change gActionLOneK hmN a (algebraMap B.RLoc (LOneK N m hmN) r) =
      algebraMap B.RLoc (LOneK N m hmN) r
    rw [halg]; exact gActionLOneK_fixes_rLocToLOneK B hmN a r)

theorem gActionIntegralEquiv_aux_mul (B : RLocCyclotomicBridge p hm hcop E)
    {N : ℕ} [NeZero N] (hmN : m ∣ N) [Algebra B.RLoc (LOneK N m hmN)]
    (halg : algebraMap B.RLoc (LOneK N m hmN) = rLocToLOneK B hmN)
    (S : Set (LOneK N m hmN)) (hS : ∀ a : (ZMod N)ˣ, ∀ s ∈ S, gActionLOneK hmN a s = s)
    (a b : (ZMod N)ˣ) (x : integralClosure (Algebra.adjoin B.RLoc S) (LOneK N m hmN)) :
    gActionIntegralEquiv_aux B hmN halg S hS (a * b) x =
      gActionIntegralEquiv_aux B hmN halg S hS b
        (gActionIntegralEquiv_aux B hmN halg S hS a x) :=
  Subtype.ext (gActionLOneK_mul hmN a b x.1)

theorem gActionIntegralEquiv_aux_one (B : RLocCyclotomicBridge p hm hcop E)
    {N : ℕ} [NeZero N] (hmN : m ∣ N) [Algebra B.RLoc (LOneK N m hmN)]
    (halg : algebraMap B.RLoc (LOneK N m hmN) = rLocToLOneK B hmN)
    (S : Set (LOneK N m hmN)) (hS : ∀ a : (ZMod N)ˣ, ∀ s ∈ S, gActionLOneK hmN a s = s)
    (x : integralClosure (Algebra.adjoin B.RLoc S) (LOneK N m hmN)) :
    gActionIntegralEquiv_aux B hmN halg S hS 1 x = x :=
  Subtype.ext <| (gActionLOneK hmN 1).injective (by
    have h := gActionLOneK_mul hmN 1 1 x.1
    rw [mul_one] at h; exact h.symm)

lemma hS_fin {N : ℕ} [NeZero N] (hmN : m ∣ N) :
    ∀ a : (ZMod N)ˣ, ∀ s ∈ ({(jUnit hmN : LOneK N m hmN)} : Set (LOneK N m hmN)),
      gActionLOneK hmN a s = s := fun a _ hs ↦ by rw [Set.mem_singleton_iff.mp hs]; exact gActionLOneK_fixes_jLOneK hmN a

lemma hS_inf {N : ℕ} [NeZero N] (hmN : m ∣ N) :
    ∀ a : (ZMod N)ˣ, ∀ s ∈ ({((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ).1} : Set (LOneK N m hmN)),
      gActionLOneK hmN a s = s := fun a _ hs ↦ by rw [Set.mem_singleton_iff.mp hs]; exact gActionLOneK_fixes_jUnit_inv hmN a

lemma hS_ov {N : ℕ} [NeZero N] (hmN : m ∣ N) :
    ∀ a : (ZMod N)ˣ, ∀ s ∈ ({(jUnit hmN : LOneK N m hmN), ((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ).1} :
        Set (LOneK N m hmN)), gActionLOneK hmN a s = s := fun a _ hs ↦ by
  rcases hs with rfl | hs
  · exact gActionLOneK_fixes_jLOneK hmN a
  · rw [Set.mem_singleton_iff.mp hs]; exact gActionLOneK_fixes_jUnit_inv hmN a

def gActionFinChart (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N] (hmN : m ∣ N)
    (a : (ZMod N)ˣ) :
    let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
    projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN) ≃ₐ[B.RLoc]
      projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN) :=
  let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
  gActionIntegralEquiv_aux B hmN rfl {(jUnit hmN : LOneK N m hmN)} (hS_fin hmN) a

def gActionInfChart (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N] (hmN : m ∣ N)
    (a : (ZMod N)ˣ) :
    let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
    projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN) ≃ₐ[B.RLoc]
      projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN) :=
  let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
  gActionIntegralEquiv_aux B hmN rfl {((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ).1} (hS_inf hmN) a

def gActionOvChart (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N] (hmN : m ∣ N)
    (a : (ZMod N)ˣ) :
    let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
    projectiveLineNormalization.overlapChart B.RLoc (jUnit hmN) ≃ₐ[B.RLoc]
      projectiveLineNormalization.overlapChart B.RLoc (jUnit hmN) :=
  let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
  gActionIntegralEquiv_aux B hmN rfl {(jUnit hmN : LOneK N m hmN),
    ((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ).1} (hS_ov hmN) a

theorem gActionIntegralEquiv_mul (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N]
    (hmN : m ∣ N) (S : Set (LOneK N m hmN))
    (hS : ∀ a : (ZMod N)ˣ, ∀ s ∈ S, gActionLOneK hmN a s = s) (a b : (ZMod N)ˣ) :
    let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
    ∀ x : integralClosure (Algebra.adjoin B.RLoc S) (LOneK N m hmN),
      gActionIntegralEquiv_aux B hmN rfl S hS (a * b) x =
        gActionIntegralEquiv_aux B hmN rfl S hS b
          (gActionIntegralEquiv_aux B hmN rfl S hS a x) :=
  fun x ↦ by
    let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
    exact gActionIntegralEquiv_aux_mul B hmN rfl S hS a b x

theorem gActionIntegralEquiv_one (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N]
    (hmN : m ∣ N) (S : Set (LOneK N m hmN))
    (hS : ∀ a : (ZMod N)ˣ, ∀ s ∈ S, gActionLOneK hmN a s = s) :
    let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
    ∀ x : integralClosure (Algebra.adjoin B.RLoc S) (LOneK N m hmN),
      gActionIntegralEquiv_aux B hmN rfl S hS 1 x = x :=
  fun x ↦ by
    let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
    exact gActionIntegralEquiv_aux_one B hmN rfl S hS x

theorem gActionOvChart_finiteChartRestriction (B : RLocCyclotomicBridge p hm hcop E)
    {N : ℕ} [NeZero N] (hmN : m ∣ N) (a : (ZMod N)ˣ) :
    let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
    ∀ x : projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN),
      gActionOvChart B hmN a (projectiveLineNormalization.finiteChartRestriction B.RLoc (jUnit hmN) x) =
        projectiveLineNormalization.finiteChartRestriction B.RLoc (jUnit hmN)
          (gActionFinChart B hmN a x) := fun x ↦ by
  let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
  apply Subtype.ext
  rw [projectiveLineNormalization.coe_finiteChartRestriction]
  change gActionLOneK hmN a
      ((projectiveLineNormalization.finiteChartRestriction B.RLoc (jUnit hmN) x : LOneK N m hmN)) =
    gActionLOneK hmN a (x : LOneK N m hmN)
  rw [projectiveLineNormalization.coe_finiteChartRestriction]

theorem gActionOvChart_infinityChartRestriction (B : RLocCyclotomicBridge p hm hcop E)
    {N : ℕ} [NeZero N] (hmN : m ∣ N) (a : (ZMod N)ˣ) :
    let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
    ∀ x : projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN),
      gActionOvChart B hmN a (projectiveLineNormalization.infinityChartRestriction B.RLoc (jUnit hmN) x) =
        projectiveLineNormalization.infinityChartRestriction B.RLoc (jUnit hmN)
          (gActionInfChart B hmN a x) := fun x ↦ by
  let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
  apply Subtype.ext
  rw [projectiveLineNormalization.coe_infinityChartRestriction]
  change gActionLOneK hmN a
      ((projectiveLineNormalization.infinityChartRestriction B.RLoc (jUnit hmN) x : LOneK N m hmN)) =
    gActionLOneK hmN a (x : LOneK N m hmN)
  rw [projectiveLineNormalization.coe_infinityChartRestriction]

theorem exists_sl2z_lift_diagSL (N : ℕ) [NeZero N] (a : (ZMod N)ˣ) :
    ∃ γ : SL(2, ℤ), Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ = diagSL N a :=
  Matrix.SpecialLinearGroup.map_intCast_zmod_surjective (diagSL N a)

theorem dvd_left_mul_diagSL {pe m : ℕ} [NeZero pe] [NeZero m] {A γ : SL(2, ℤ)}
    (hA : (pe : ℤ) ∣ A 1 0) {a : (ZMod (pe * m))ˣ}
    (hγ : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (pe * m))) γ = diagSL (pe * m) a) :
    (pe : ℤ) ∣ (γ * A) 1 0 := by
  have h10 : ((γ * A) 1 0 : ZMod (pe * m)) = (a : ZMod (pe * m)) * (A 1 0 : ZMod (pe * m)) := by
    have hm : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (pe * m))) (γ * A) =
        diagSL (pe * m) a * Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (pe * m))) A := by
      rw [map_mul, hγ]
    have h := congrArg (fun M : SL(2, ZMod (pe * m)) ↦ M 1 0) hm
    change (((γ * A) 1 0 : ℤ) : ZMod (pe * m)) =
      (diagSL (pe * m) a * Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (pe * m))) A) 1 0 at h
    rw [h, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    simp [diagSL]
  have hpe : (((γ * A) 1 0 : ℤ) : ZMod pe) = 0 := by
    have h0 := congrArg (ZMod.castHom (dvd_mul_right pe m) (ZMod pe)) h10
    have hA0 : ((A 1 0 : ℤ) : ZMod pe) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ pe).mpr hA
    simp only [map_intCast, map_mul] at h0
    rw [h0, hA0, mul_zero]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ pe).mp hpe

theorem cuspLOneKFracHom_gAction {B : RLocCyclotomicBridge p hm hcop E}
    {pe : ℕ} [NeZero pe] (C : CuspLocalLiftBridge B (dvd_mul_left m pe))
    (A γ : SL(2, ℤ)) {a : (ZMod (pe * m))ˣ}
    (hγ : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (pe * m))) γ =
      diagSL (pe * m) a) (F : LOneK (pe * m) m (dvd_mul_left m pe)) :
    cuspLOneKFracHom C A (gActionLOneK (dvd_mul_left m pe) a F) =
      cuspLOneKFracHom C (γ * A) F := by
  apply Subtype.ext
  dsimp only [cuspLOneKFracHom]
  have h_eq : unop (modularFunctionFieldActionZMod (pe * m)
        (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (pe * m))) A))
      (gActionLOneK (dvd_mul_left m pe) a F).1 =
    unop (modularFunctionFieldActionZMod (pe * m)
        (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (pe * m))) (γ * A))) F.1 := by
    change unop (modularFunctionFieldActionZMod (pe * m)
          (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (pe * m))) A))
        (unop (modularFunctionFieldGLAction (pe * m) (diagSL (pe * m) a)) F.1) = _
    rw [← hγ, ← modularFunctionFieldGLAction_toGL, ← modularFunctionFieldGLAction_toGL,
      ← RingAut.mul_apply, ← unop_mul, ← map_mul (modularFunctionFieldGLAction (pe * m)),
      ← map_mul (Matrix.SpecialLinearGroup.toGL (R := ZMod (pe * m))),
      ← map_mul (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (pe * m))))]
  exact congrArg (fun z : modularFunctionField (pe * m) ↦
    laurentQExpansion (cuspDatumInftyGamma (pe * m)) (z : MeromorphicFunction _)) h_eq

theorem cuspEvalHom_gActionInfChart {B : RLocCyclotomicBridge p hm hcop E}
    {pe : ℕ} [NeZero pe] (C : CuspLocalLiftBridge B (dvd_mul_left m pe))
    (hcop_pe : Nat.Coprime m pe) (A γ : SL(2, ℤ)) (hA10 : (pe : ℤ) ∣ A 1 0)
    {a : (ZMod (pe * m))ˣ}
    (hγ : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (pe * m))) γ =
      diagSL (pe * m) a) :
    ∀ x : (let _ : Algebra B.RLoc (LOneK (pe * m) m (dvd_mul_left m pe)) :=
        (rLocToLOneK B (dvd_mul_left m pe)).toAlgebra
      projectiveLineNormalization.infinityChart B.RLoc (jUnit (N := pe * m) (dvd_mul_left m pe))),
      cuspEvalHom C hcop_pe A hA10 (gActionInfChart B (dvd_mul_left m pe) a x) =
        cuspEvalHom C hcop_pe (γ * A) (dvd_left_mul_diagSL hA10 hγ) x := fun x ↦ by
  let _ : Algebra B.RLoc (LOneK (pe * m) m (dvd_mul_left m pe)) :=
    (rLocToLOneK B (dvd_mul_left m pe)).toAlgebra
  have hps : cuspPowerSeriesHom C hcop_pe A hA10 (gActionInfChart B (dvd_mul_left m pe) a x) =
      cuspPowerSeriesHom C hcop_pe (γ * A) (dvd_left_mul_diagSL hA10 hγ) x := by
    apply rLocPowerSeries_injective C
    change laurentSeriesOfRN C ((exists_cuspPowerSeries_aux C hcop_pe A hA10 rfl _).choose.map C.rLocToRN) =
      laurentSeriesOfRN C ((exists_cuspPowerSeries_aux C hcop_pe (γ * A)
        (dvd_left_mul_diagSL hA10 hγ) rfl x).choose.map C.rLocToRN)
    rw [(exists_cuspPowerSeries_aux C hcop_pe A hA10 rfl _).choose_spec,
      (exists_cuspPowerSeries_aux C hcop_pe (γ * A) (dvd_left_mul_diagSL hA10 hγ) rfl x).choose_spec]
    exact congrArg (fun z : fracRNPowerSeries C ↦ z.1) (cuspLOneKFracHom_gAction C A γ hγ x.1)
  exact congrArg PowerSeries.constantCoeff hps

private lemma exists_gInvariant_crt_pair_abstract {RLoc A_inf G : Type} [CommRing RLoc]
    [IsLocalRing RLoc] [CommRing A_inf] [Algebra RLoc A_inf] [Group G] [Fintype G]
    (act : G → (A_inf ≃ₐ[RLoc] A_inf)) (act_one : ∀ x, act 1 x = x)
    (act_mul : ∀ a b x, act (a * b) x = act b (act a x)) (ev₁ ev₂ : A_inf →ₐ[RLoc] RLoc)
    (ev_g : G → A_inf →ₐ[RLoc] RLoc) (hev : ∀ g x, ev₁ (act g x) = ev_g g x)
    (hsep : ∀ g : G, ∃ f : A_inf,
      IsLocalRing.residue RLoc (ev_g g f) ≠ IsLocalRing.residue RLoc (ev₂ f)) :
    ∃ F : A_inf, (∀ g : G, act g F = F) ∧
      IsLocalRing.residue RLoc (ev₁ F) = 1 ∧ IsLocalRing.residue RLoc (ev₂ F) = 0 := by
  have hstep (b : G) : ∃ h : A_inf,
      IsLocalRing.residue RLoc (ev_g b h) = 1 ∧ IsLocalRing.residue RLoc (ev₂ h) = 0 := by
    obtain ⟨f, hf⟩ := hsep b
    set r₁ := IsLocalRing.residue RLoc (ev_g b f); set r₂ := IsLocalRing.residue RLoc (ev₂ f)
    obtain ⟨c, hc⟩ := IsLocalRing.residue_surjective (r₁ - r₂)⁻¹
    obtain ⟨d, hd⟩ := IsLocalRing.residue_surjective r₂
    refine ⟨c • (f - algebraMap RLoc A_inf d), ?_, ?_⟩
    · rw [Algebra.smul_def, map_mul, map_sub, AlgHom.commutes, AlgHom.commutes]
      change IsLocalRing.residue RLoc c * (IsLocalRing.residue RLoc (ev_g b f) -
        IsLocalRing.residue RLoc d) = 1
      rw [hc, hd, inv_mul_cancel₀ (sub_ne_zero.mpr hf)]
    · rw [Algebra.smul_def, map_mul, map_sub, AlgHom.commutes, AlgHom.commutes]
      change IsLocalRing.residue RLoc c * (IsLocalRing.residue RLoc (ev₂ f) -
        IsLocalRing.residue RLoc d) = 0
      rw [hd, sub_self, mul_zero]
  choose h hh1 hh2 using hstep; let x₀ := ∏ b : G, (1 - h b)
  have hx₀1 (b : G) : IsLocalRing.residue RLoc (ev_g b x₀) = 0 := by
    simp only [x₀, map_prod, map_sub, map_one]
    exact Finset.prod_eq_zero (Finset.mem_univ b) (by rw [hh1 b, sub_self])
  have hx₀2 : IsLocalRing.residue RLoc (ev₂ x₀) = 1 := by
    simp only [x₀, map_prod, map_sub, map_one]
    exact Finset.prod_eq_one fun b _ ↦ by rw [hh2 b, sub_zero]
  let F := ∏ b : G, act b (1 - x₀)
  refine ⟨F, fun g ↦ ?_, ?_, ?_⟩
  · dsimp only [F]; rw [map_prod]
    exact Finset.prod_equiv (Equiv.mulRight g) (fun _ ↦ by simp) fun b _ ↦ (act_mul b g (1 - x₀)).symm
  · simp only [F, map_prod]; refine Finset.prod_eq_one fun b _ ↦ ?_
    rw [hev b (1 - x₀), map_sub, map_one, map_sub, map_one, hx₀1 b, sub_zero]
  · simp only [F, map_prod]; refine Finset.prod_eq_zero (Finset.mem_univ (1 : G)) ?_
    rw [act_one, map_sub, map_one, map_sub, map_one, hx₀2, sub_self]

/-- For `3 ≤ pe * m` and two cusps `A₁, A₂` in distinct `(ZMod (pe * m))ˣ`-orbits of
`Gamma1 (pe * m)`-cusps, there exists a `(ZMod (pe * m))ˣ`-invariant element of
`infinityChart B.RLoc (jUnit hmN)` evaluating to `1 mod 𝔪` at `A₁` and `0 mod 𝔪` at `A₂`. -/
theorem exists_gInvariant_crt_pair_infChart (B : RLocCyclotomicBridge p hm hcop E)
    {pe : ℕ} [NeZero pe] (C : CuspLocalLiftBridge B (dvd_mul_left m pe))
    (hN3 : 3 ≤ pe * m) (hcop_pe : Nat.Coprime m pe) (A₁ A₂ : SL(2, ℤ))
    (hA1 : (pe : ℤ) ∣ A₁ 1 0) (hA2 : (pe : ℤ) ∣ A₂ 1 0)
    (hsep : ∀ γ : SL(2, ℤ), ∀ a : (ZMod (pe * m))ˣ,
      Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (pe * m))) γ = diagSL (pe * m) a →
      (Gamma1 (pe * m)).cuspOrbitOfSL2Z (γ * A₁) ≠ (Gamma1 (pe * m)).cuspOrbitOfSL2Z A₂) :
    let _ : Algebra B.RLoc (LOneK (pe * m) m (dvd_mul_left m pe)) :=
      (rLocToLOneK B (dvd_mul_left m pe)).toAlgebra
    let A_inf := projectiveLineNormalization.infinityChart B.RLoc
      (jUnit (N := pe * m) (dvd_mul_left m pe))
    ∃ F : A_inf,
      (∀ g : (ZMod (pe * m))ˣ, gActionInfChart B (dvd_mul_left m pe) g F = F) ∧
      IsLocalRing.residue B.RLoc (cuspEvalHom C hcop_pe A₁ hA1 F) = 1 ∧
      IsLocalRing.residue B.RLoc (cuspEvalHom C hcop_pe A₂ hA2 F) = 0 := by
  let _ : Algebra B.RLoc (LOneK (pe * m) m (dvd_mul_left m pe)) :=
    (rLocToLOneK B (dvd_mul_left m pe)).toAlgebra
  refine exists_gInvariant_crt_pair_abstract (gActionInfChart B (dvd_mul_left m pe))
    (gActionIntegralEquiv_one B (dvd_mul_left m pe) _ (hS_inf (dvd_mul_left m pe)))
    (gActionIntegralEquiv_mul B (dvd_mul_left m pe) _ (hS_inf (dvd_mul_left m pe)))
    (cuspEvalHom C hcop_pe A₁ hA1) (cuspEvalHom C hcop_pe A₂ hA2)
    (fun b ↦ cuspEvalHom C hcop_pe
      ((exists_sl2z_lift_diagSL (pe * m) b).choose * A₁)
      (dvd_left_mul_diagSL hA1 (exists_sl2z_lift_diagSL (pe * m) b).choose_spec))
    (fun b x ↦ cuspEvalHom_gActionInfChart C hcop_pe A₁ _ hA1
      (exists_sl2z_lift_diagSL (pe * m) b).choose_spec x)
    fun b ↦ ?_
  by_contra hall; push Not at hall
  exact hsep _ b (exists_sl2z_lift_diagSL (pe * m) b).choose_spec
    (cuspOrbitOfSL2Z_Gamma1_eq_of_cuspEvalHom_residue_eq B C hN3 hcop_pe _ A₂ _ hA2 hall)

end ModPCuspSep

end Lib.HilbertModularForms.Silliman.DegreeOne
