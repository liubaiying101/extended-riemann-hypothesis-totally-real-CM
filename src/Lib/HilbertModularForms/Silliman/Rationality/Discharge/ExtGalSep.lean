module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtBaseQ0
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtGalChar
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Galois Reciprocity for Orbit-Separation Theta Constants (`ExtGalSep`)

Proves `sepBaseConstDelta` and `rmSepThetaBaseQSeries_gal`, giving the exact `ζ_sep_ext` scalar
factor picked up by `rmSepThetaBaseQSeries` under `ζ ↦ ζ ^ c`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain NumberField Submodule TauCeti
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section SepGalReciprocity

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

/-- Twist a level pair `c = (s, ω)` by multiplying both second coordinates by `k : ℤ`. -/
def twistLevelPair {ep : ExtParams P 𝔫 cl} (c_pair : ExtLevelPair ep) (k : ℤ) : ExtLevelPair ep :=
  ((c_pair.1.1, k • c_pair.1.2), (c_pair.2.1, k • c_pair.2.2))

/-- Constant phase delta integer for `rmSepThetaBaseQSeries` under `ζ ↦ ζ ^ k`. -/
def sepBaseConstDelta (ep : ExtParams P 𝔫 cl) (c_pair : ExtLevelPair ep) (k : ℤ) : ℤ :=
  (Algebra.trace ℚ F ((extSepPhaseOrder ep : F) * ep.e *
    rmLevelAbChar0 (P.t cl) ep.e 1 ep.r ep.i (twistLevelPair c_pair k) *
    rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i (twistLevelPair c_pair k))).num -
  k * (Algebra.trace ℚ F ((extSepPhaseOrder ep : F) * ep.e *
    rmLevelAbChar0 (P.t cl) ep.e 1 ep.r ep.i c_pair *
    rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i c_pair)).num

omit [NumberField.IsTotallyReal F] in
private lemma sep_rat_num_trace {x : F}
    (hx : x ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
    ((Algebra.trace ℚ F x).num : ℚ) = Algebra.trace ℚ F x := by
  obtain ⟨k, hk⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mp hx 1
    (FractionalIdeal.one_mem_one _)
  rw [← (by simpa [Algebra.traceForm_apply] using hk : (k : ℚ) = Algebra.trace ℚ F x), Rat.num_intCast]

omit [NumberField.IsTotallyReal F] in
private lemma sep_rat_num_add {x y : F}
    (hx : x ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (hy : y ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
    (Algebra.trace ℚ F (x + y)).num =
      (Algebra.trace ℚ F x).num + (Algebra.trace ℚ F y).num := by
  have h1 := sep_rat_num_trace hx; have h2 := sep_rat_num_trace hy
  have h12 := sep_rat_num_trace (Submodule.add_mem _ hx hy)
  exact Rat.intCast_injective (by push_cast; rw [h1, h2, h12, map_add])

private lemma rmSepChar1_twist_diff_mem (ep : ExtParams P 𝔫 cl) (c_pair : ExtLevelPair ep) (k : ℤ) :
    rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i (twistLevelPair c_pair k) -
      k • rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i c_pair ∈ rmLatIdeal1 (P.t cl) := by
  have hsub {N : ℕ} (t : RMDualIndex1 (P.t cl) ep.e N) :
      (if t = 0 then (0 : F) else rmDualLift1 (P.t cl) ep.e N t) -
        (Quotient.out t : rmDualIdeal1 ep.e N).1 ∈ rmLatIdeal1 (P.t cl) := by
    by_cases ht : t = 0
    · simp only [ht, ↓reduceIte, zero_sub, neg_mem_iff]
      exact (Submodule.Quotient.mk_eq_zero ((rmLatIdeal1 (P.t cl)).submoduleOf (rmDualIdeal1 ep.e N))).mp
        (by rw [← ht]; exact Quotient.out_eq t)
    · simp only [ht, ↓reduceIte, rmDualLift1, sub_self, zero_mem]
  have hq {N : ℕ} (t : RMDualIndex1 (P.t cl) ep.e N) :
      (Quotient.out (k • t) : rmDualIdeal1 ep.e N).1 -
        k • (Quotient.out t : rmDualIdeal1 ep.e N).1 ∈ rmLatIdeal1 (P.t cl) := by
    have hmk : Submodule.Quotient.mk (Quotient.out (k • t)) =
        ((rmLatIdeal1 (P.t cl)).submoduleOf (rmDualIdeal1 ep.e N)).mkQ
          (k • (Quotient.out t : rmDualIdeal1 ep.e N)) := by
      have hL : Submodule.Quotient.mk (Quotient.out (k • t)) = k • t := Quotient.out_eq _
      have hR : ((rmLatIdeal1 (P.t cl)).submoduleOf (rmDualIdeal1 ep.e N)).mkQ
          (k • (Quotient.out t : rmDualIdeal1 ep.e N)) = k • t := by
        rw [map_zsmul]; exact congrArg (k • ·) (Quotient.out_eq t)
      exact hL.trans hR.symm
    exact (Submodule.Quotient.eq ((rmLatIdeal1 (P.t cl)).submoduleOf (rmDualIdeal1 ep.e N))).mp hmk
  have hd {N : ℕ} (t : RMDualIndex1 (P.t cl) ep.e N) :
      (if k • t = 0 then (0 : F) else rmDualLift1 (P.t cl) ep.e N (k • t)) -
        k • (if t = 0 then (0 : F) else rmDualLift1 (P.t cl) ep.e N t) ∈ rmLatIdeal1 (P.t cl) := by
    rw [show (if k • t = 0 then (0 : F) else rmDualLift1 (P.t cl) ep.e N (k • t)) -
        k • (if t = 0 then (0 : F) else rmDualLift1 (P.t cl) ep.e N t) =
        ((if k • t = 0 then (0 : F) else rmDualLift1 (P.t cl) ep.e N (k • t)) -
          (Quotient.out (k • t) : rmDualIdeal1 ep.e N).1) +
        ((Quotient.out (k • t) : rmDualIdeal1 ep.e N).1 -
          k • (Quotient.out t : rmDualIdeal1 ep.e N).1) -
        k • ((if t = 0 then (0 : F) else rmDualLift1 (P.t cl) ep.e N t) -
          (Quotient.out t : rmDualIdeal1 ep.e N).1) by rw [smul_sub]; abel]
    exact sub_mem (add_mem (hsub _) (hq t)) ((rmLatIdeal1 (P.t cl)).smul_mem k (hsub t))
  let d2k := if k • c_pair.2.2 = 0 then (0 : F) else rmDualLift1 (P.t cl) ep.e _ (k • c_pair.2.2)
  let d1k := if k • c_pair.1.2 = 0 then (0 : F) else rmDualLift1 (P.t cl) ep.e _ (k • c_pair.1.2)
  let d2 := if c_pair.2.2 = 0 then (0 : F) else rmDualLift1 (P.t cl) ep.e _ c_pair.2.2
  let d1 := if c_pair.1.2 = 0 then (0 : F) else rmDualLift1 (P.t cl) ep.e _ c_pair.1.2
  have hsum : rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i (twistLevelPair c_pair k) -
      k • rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i c_pair =
      (ep.r : ℤ) • ((d2k - k • d2) + (d1k - k • d1)) := by
    change (ep.r : F) * (d2k + d1k) - (k : ℤ) • ((ep.r : F) * (d2 + d1)) =
      (ep.r : ℤ) • ((d2k - (k : ℤ) • d2) + (d1k - (k : ℤ) • d1))
    simp only [zsmul_eq_mul, Int.cast_natCast]; ring
  rw [hsum]
  exact (rmLatIdeal1 (P.t cl)).smul_mem _ (add_mem (hd c_pair.2.2) (hd c_pair.1.2))

private lemma rmSepPhaseInt_twist_mod (ep : ExtParams P 𝔫 cl) (c_pair : ExtLevelPair ep) (k : ℤ)
    (x : 𝓞 F) :
    (extSepPhaseOrder ep : ℤ) ∣
      rmSepPhaseInt ep (twistLevelPair c_pair k) x - k * rmSepPhaseInt ep c_pair x -
        sepBaseConstDelta ep c_pair k := by
  let M_sep := extSepPhaseOrder ep
  have he0 : ep.e ≠ 0 := ne_zero_of_isTotallyPositive ep.he.2.1
  have hNF : ((2 * ep.r' : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (mul_ne_zero two_ne_zero ep.hr'.pos.ne')
  have hmul : (2 * (ep.r' : F)) * ep.e = 2 * (↑ep.r ^ ep.i * ↑ep.r) * (↑(1 : ℕ) : F) * ep.e := by
    dsimp only [ExtParams.r']; push_cast; ring
  have hne : (2 * (↑ep.r ^ ep.i * ↑ep.r) * (↑(1 : ℕ) : F) * ep.e : F) ≠ 0 := by
    rw [← hmul]; exact_mod_cast mul_ne_zero hNF he0
  have hb_dual (t : ExtLevelPair ep) :
      (2 * (ep.r' : F) * ep.e) * rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i t ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have h := (rmLevelAbChar_mem (P.t cl) ep.he one_ne_zero ep.hr.pos.ne' ep.i t).2
    rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at h
    obtain ⟨z, hz, hyz⟩ := h; rwa [hmul, hyz, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  have ha_P (t : ExtLevelPair ep) :
      (2 * (ep.r' : F) * ep.e) * rmLevelAbChar0 (P.t cl) ep.e 1 ep.r ep.i t ∈
        (P.t cl : FractionalIdeal (𝓞 F)⁰ F) := by
    have h := (rmLevelAbChar_mem (P.t cl) ep.he one_ne_zero ep.hr.pos.ne' ep.i t).1
    rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at h
    obtain ⟨p, hp, hyp⟩ := h; rwa [hmul, hyp, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  have hx_dual (t : ExtLevelPair ep) :
      (M_sep : F) * ep.e * (x : F) * rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i t ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [show (M_sep : F) * ep.e * (x : F) * rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i t =
        ((2 * (ep.r' : 𝓞 F) * (polDegree (P.t cl) ep.e : 𝓞 F) * x : 𝓞 F)) •
          ((2 * (ep.r' : F) * ep.e) * rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i t) by
      simp only [M_sep, extSepPhaseOrder, Algebra.smul_def, map_mul, map_natCast, map_ofNat]
      push_cast; ring]
    exact Submodule.smul_mem _ _ (hb_dual t)
  have ha_dual (t : ExtLevelPair ep) :
      (M_sep : F) * ep.e * rmLevelAbChar0 (P.t cl) ep.e 1 ep.r ep.i t *
          rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i t ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have h1 : (polDegree (P.t cl) ep.e : F) * ep.e⁻¹ *
        ((2 * (ep.r' : F) * ep.e) * rmLevelAbChar0 (P.t cl) ep.e 1 ep.r ep.i t) ∈
        (1 : FractionalIdeal (𝓞 F)⁰ F) :=
      (polDegree_mul_inv_e_P_le (P.t cl) ep.he)
        (FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ _) (ha_P t))
    have hm := FractionalIdeal.mul_mem_mul h1 (hb_dual t); rw [one_mul] at hm
    rwa [show (polDegree (P.t cl) ep.e : F) * ep.e⁻¹ *
        ((2 * (ep.r' : F) * ep.e) * rmLevelAbChar0 (P.t cl) ep.e 1 ep.r ep.i t) *
        ((2 * (ep.r' : F) * ep.e) * rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i t) =
        (M_sep : F) * ep.e * rmLevelAbChar0 (P.t cl) ep.e 1 ep.r ep.i t *
          rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i t by
      dsimp only [M_sep, extSepPhaseOrder]; push_cast; field_simp [he0]; ring] at hm
  have hsplit (t : ExtLevelPair ep) : rmSepPhaseInt ep t x =
      (Algebra.trace ℚ F ((M_sep : F) * ep.e * (x : F) * rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i t)).num +
      (Algebra.trace ℚ F ((M_sep : F) * ep.e * rmLevelAbChar0 (P.t cl) ep.e 1 ep.r ep.i t *
        rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i t)).num := by
    dsimp only [rmSepPhaseInt]
    rw [show (M_sep : F) * ep.e * ((x : F) + rmLevelAbChar0 (P.t cl) ep.e 1 ep.r ep.i t) *
        rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i t =
        (M_sep : F) * ep.e * (x : F) * rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i t +
        (M_sep : F) * ep.e * rmLevelAbChar0 (P.t cl) ep.e 1 ep.r ep.i t *
          rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i t by ring]
    exact sep_rat_num_add (hx_dual t) (ha_dual t)
  have htr_mem : ep.e * (x : F) *
      (rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i (twistLevelPair c_pair k) -
        k • rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i c_pair) ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hlat : rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i (twistLevelPair c_pair k) -
        k • rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i c_pair ∈
        ((P.t cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
          FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) := by
      rw [← TauCeti.HilbertModular.coe_polarizationCoordinateIdeal]
      exact rmSepChar1_twist_diff_mem ep c_pair k
    have hxe : ep.e * (x : F) ∈ (P.t cl : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [show ep.e * (x : F) = x • ep.e by rw [Algebra.smul_def]; ring]
      exact ((P.t cl : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem _ ep.he.1
    have hm := FractionalIdeal.mul_mem_mul hxe hlat
    rwa [← mul_assoc, mul_inv_cancel₀ (P.t cl).ne_zero, one_mul] at hm
  obtain ⟨m, hm⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mp htr_mem 1
    (FractionalIdeal.one_mem_one _)
  have hm_tr : (m : ℚ) = Algebra.trace ℚ F (ep.e * (x : F) *
      (rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i (twistLevelPair c_pair k) -
        k • rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i c_pair)) := by
    simpa [Algebra.traceForm_apply] using hm
  have hq : (((Algebra.trace ℚ F ((M_sep : F) * ep.e * (x : F) *
        rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i (twistLevelPair c_pair k))).num -
      k * (Algebra.trace ℚ F ((M_sep : F) * ep.e * (x : F) *
        rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i c_pair)).num : ℤ) : ℚ) = (M_sep : ℚ) * (m : ℚ) := by
    push_cast [sep_rat_num_trace (hx_dual (twistLevelPair c_pair k)), sep_rat_num_trace (hx_dual c_pair)]
    rw [hm_tr, ← smul_eq_mul (M_sep : ℚ), ← map_smul (Algebra.trace ℚ F),
      show (k : ℚ) * Algebra.trace ℚ F ((M_sep : F) * ep.e * (x : F) *
        rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i c_pair) =
        Algebra.trace ℚ F ((k : F) * ((M_sep : F) * ep.e * (x : F) *
          rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i c_pair)) from by
        rw [← zsmul_eq_mul, ← map_zsmul (Algebra.trace ℚ F), zsmul_eq_mul], ← map_sub]
    congr 1; simp only [Algebra.smul_def, eq_intCast]; push_cast; ring
  have hz : (Algebra.trace ℚ F ((M_sep : F) * ep.e * (x : F) *
        rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i (twistLevelPair c_pair k))).num -
      k * (Algebra.trace ℚ F ((M_sep : F) * ep.e * (x : F) *
        rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i c_pair)).num = (M_sep : ℤ) * m :=
    Rat.intCast_injective (by simpa [Int.cast_mul] using hq)
  refine ⟨m, ?_⟩
  rw [hsplit (twistLevelPair c_pair k), hsplit c_pair]
  change _ = (M_sep : ℤ) * m; dsimp only [sepBaseConstDelta]
  linear_combination hz

theorem rmSepThetaBaseQSeries_gal (ep : ExtParams P 𝔫 cl) (c_pair : ExtLevelPair ep) (k : ℤ) :
    rmSepThetaBaseQSeries ep c_pair ((ζ_sep_ext ep) ^ k) =
      ((ζ_sep_ext ep ^ (-sepBaseConstDelta ep c_pair k) : (O_ext ep)ˣ) : O_ext ep) •
        rmSepThetaBaseQSeries ep (twistLevelPair c_pair k) (ζ_sep_ext ep) := by
  refine FormalQSeries.ext (funext fun ν ↦ ?_)
  rw [Algebra.smul_def]
  have hc0 : (algebraMap (O_ext ep) (FormalQSeries F (rmSepQLattice ep) (O_ext ep))
        ((ζ_sep_ext ep ^ (-sepBaseConstDelta ep c_pair k) : (O_ext ep)ˣ) : O_ext ep) *
      rmSepThetaBaseQSeries ep (twistLevelPair c_pair k) (ζ_sep_ext ep)).coeff ν =
      ((ζ_sep_ext ep ^ (-sepBaseConstDelta ep c_pair k) : (O_ext ep)ˣ) : O_ext ep) *
        (rmSepThetaBaseQSeries ep (twistLevelPair c_pair k) (ζ_sep_ext ep)).coeff ν := by
    classical
    change ∑ p ∈ posPairs (rmSepQLattice ep) ν,
        (if p.1 = PosSupport.zero (rmSepQLattice ep) then _ else 0) * _ = _
    rw [Finset.sum_eq_single (PosSupport.zero (rmSepQLattice ep), ν)
      (fun ⟨x, y⟩ hxy hne ↦ if hx : x = PosSupport.zero (rmSepQLattice ep) then False.elim <| hne <|
        Prod.ext hx <| Subtype.ext <| by simpa [hx, PosSupport.zero] using FormalQSeries.mem_posPairs.mp hxy
        else by simp [hx])
      fun h ↦ False.elim (h (FormalQSeries.mem_posPairs.mpr (zero_add ν.1)))]
    simp
  rw [hc0]
  have ha_eq : rmLevelAbChar0 (P.t cl) ep.e 1 ep.r ep.i (twistLevelPair c_pair k) =
      rmLevelAbChar0 (P.t cl) ep.e 1 ep.r ep.i c_pair := rfl
  change ∑ x ∈ (finite_rmSepQuadExp_fiber ep c_pair ν.1).toFinset, _ =
    ((ζ_sep_ext ep ^ (-sepBaseConstDelta ep c_pair k) : (O_ext ep)ˣ) : O_ext ep) *
      ∑ x ∈ (finite_rmSepQuadExp_fiber ep (twistLevelPair c_pair k) ν.1).toFinset, _
  have hfib_eq : (finite_rmSepQuadExp_fiber ep (twistLevelPair c_pair k) ν.1).toFinset =
      (finite_rmSepQuadExp_fiber ep c_pair ν.1).toFinset := by
    ext x; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, rmSepQuadExp, ha_eq]
  rw [hfib_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  obtain ⟨q, hq⟩ := rmSepPhaseInt_twist_mod ep c_pair k x
  have hphase : rmSepPhaseInt ep (twistLevelPair c_pair k) x =
      k * rmSepPhaseInt ep c_pair x + sepBaseConstDelta ep c_pair k + (extSepPhaseOrder ep : ℤ) * q := by
    linear_combination hq
  have hpow : (ζ_sep_ext ep) ^ rmSepPhaseInt ep (twistLevelPair c_pair k) x =
      (ζ_sep_ext ep ^ sepBaseConstDelta ep c_pair k) *
        ((ζ_sep_ext ep ^ k) ^ rmSepPhaseInt ep c_pair x) := by
    rw [hphase, zpow_add, zpow_add, zpow_mul, zpow_mul, zpow_natCast,
      zeta_sep_order_eq ep, one_zpow, mul_one, mul_comm]
  exact congrArg Units.val (show ((ζ_sep_ext ep ^ k) ^ rmSepPhaseInt ep c_pair x) =
      (ζ_sep_ext ep ^ (-sepBaseConstDelta ep c_pair k)) *
        (ζ_sep_ext ep ^ rmSepPhaseInt ep (twistLevelPair c_pair k) x) by
    rw [hpow, ← mul_assoc, zpow_neg, inv_mul_cancel, one_mul])

theorem formalQSeriesOfLe_smul {M₁ M₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hle : (M₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ M₂) {R : Type} [CommRing R] (a : R)
    (f : FormalQSeries F M₁ R) :
    formalQSeriesOfLe hle R (a • f) = a • formalQSeriesOfLe hle R f := by
  classical
  rw [Algebra.smul_def, map_mul, Algebra.smul_def]; congr 1
  ext ν; change (if h : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) then
    if (⟨ν.1, h, ν.2.2⟩ : PosSupport M₁) = PosSupport.zero M₁ then a else 0 else 0) =
    if ν = PosSupport.zero M₂ then a else 0
  by_cases h0 : ν.1 = 0
  · simp [Subtype.ext_iff, PosSupport.zero, h0, FractionalIdeal.zero_mem]
  · simp [Subtype.ext_iff, PosSupport.zero, h0]

theorem pow_smul_unit {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {R : Type} [CommRing R]
    (a : Rˣ) (f : FormalQSeries F M R) (m : ℕ) :
    ((a : R) • f) ^ m = ((a ^ m : Rˣ) : R) • (f ^ m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_succ, ih, smul_mul_assoc, mul_smul_comm, smul_smul, pow_succ]; rfl

end SepGalReciprocity

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
