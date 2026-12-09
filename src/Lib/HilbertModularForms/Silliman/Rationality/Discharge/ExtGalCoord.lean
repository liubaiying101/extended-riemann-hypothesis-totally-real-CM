module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtGalChar
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtGalSep
public import Lib.HilbertModularForms.Silliman.Rationality.N3GalLReciprocity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Galois Reciprocity of `rmExtCoordQSeries` and `rmExtRatioQSeries` (`ExtGalCoord`)

Proves `rmExtCoordQSeries_gal`, `rmExtDenomQSeries_gal_fixed`, and `rmExtRatioQSeries_gal` with
explicit `galPhaseUnit ep σ j : (O_ext ep)ˣ` (`galPhaseUnit ep σ (Sum.inl (Sum.inl 0)) = 1`,
`galPhaseUnit ep σ (Sum.inl (Sum.inr ())) = 1`).
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain NumberField Submodule TauCeti
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section PhaseUnitAndReciprocity

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

def augConstDelta (ep : ExtParams P 𝔫 cl)
    (s : RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1)) (c : ℤ) : ℤ :=
  let N := ep.r' * ep.r' * 1
  let M := Nat.card (RMLevelIndex (P.t cl) ep.e N)
  (-((M / 2 : ℕ) : ℤ) * (Algebra.trace ℚ F (((M : F) * rmLevelU0 (P.t cl) ep.e N (s.1, c • s.2)) *
    (((N : F) * ep.e) * rmLevelU1 (P.t cl) ep.e N (s.1, c • s.2)))).num) -
  c * (-((M / 2 : ℕ) : ℤ) * (Algebra.trace ℚ F (((M : F) * rmLevelU0 (P.t cl) ep.e N s) *
    (((N : F) * ep.e) * rmLevelU1 (P.t cl) ep.e N s))).num)

def evConstDelta (ep : ExtParams P 𝔫 cl)
    (s : RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫)) (c : ℤ) : ℤ :=
  let N2 := extEvenLevel F 𝔫
  let M_ev := extEvenPhaseOrder ep
  (Algebra.trace ℚ F (4 * (M_ev : F) * ep.e * rmLevelU0 (P.t cl) ep.e N2 (s.1, c • s.2) *
    rmLevelU1 (P.t cl) ep.e N2 (s.1, c • s.2))).num -
  c * (Algebra.trace ℚ F (4 * (M_ev : F) * ep.e * rmLevelU0 (P.t cl) ep.e N2 s *
    rmLevelU1 (P.t cl) ep.e N2 s)).num

/-- Unit scalar factor `λ_σ j ∈ (O_ext ep)ˣ` picked up by `rmExtCoordQSeries` under `σ`. -/
def galPhaseUnit (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ)) :
    ExtIndex ep → (O_ext ep)ˣ
  | Sum.inl (Sum.inl s) =>
      ζ_aug_ext ep ^ (-(4 * 2 ^ Module.finrank ℚ F : ℤ) *
        augConstDelta ep s (galCycloChar ep σ : ℤ))
  | Sum.inl (Sum.inr ()) => 1
  | Sum.inr (Sum.inl s) =>
      ζ_ev_ext ep ^ (-(4 * 2 ^ Module.finrank ℚ F : ℤ) *
        evConstDelta ep s (galCycloChar ep σ : ℤ))
  | Sum.inr (Sum.inr p) =>
      ζ_sep_ext ep ^ (-(sepBaseConstDelta ep p.1 (galCycloChar ep σ : ℤ) +
        ((4 * 2 ^ Module.finrank ℚ F - 1 : ℕ) : ℤ) *
          sepBaseConstDelta ep p.2 (galCycloChar ep σ : ℤ)))

@[simp]
lemma galPhaseUnit_denom (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ)) :
    galPhaseUnit ep σ (Sum.inl (Sum.inl 0)) = 1 := by
  let z0 : RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1) := 0
  have hu0 : rmLevelU0 (P.t cl) ep.e (ep.r' * ep.r' * 1) z0 = 0 := by simp [rmLevelU0, z0]
  have hu1 : rmLevelU1 (P.t cl) ep.e (ep.r' * ep.r' * 1) z0 = 0 := by simp [rmLevelU1, z0]
  have htw : (z0.1, (galCycloChar ep σ : ℤ) • z0.2) = z0 := Prod.ext rfl (smul_zero _)
  have h0 : augConstDelta ep z0 (galCycloChar ep σ : ℤ) = 0 := by
    dsimp only [augConstDelta]; rw [htw, hu0, hu1]; simp
  change ζ_aug_ext ep ^ (-(4 * 2 ^ Module.finrank ℚ F : ℤ) * augConstDelta ep z0 _) = 1
  rw [h0, mul_zero, zpow_zero]

@[simp]
lemma galPhaseUnit_augE0 (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ)) :
    galPhaseUnit ep σ (Sum.inl (Sum.inr ())) = 1 := rfl

private lemma constHom_mul_coeff {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {R : Type} [CommRing R]
    (a : R) (f : FormalQSeries F M R) (ν : PosSupport M) :
    (a • f).coeff ν = a * f.coeff ν := by
  classical
  rw [Algebra.smul_def]
  change ∑ p ∈ posPairs M ν, (if p.1 = PosSupport.zero M then a else 0) * f.coeff p.2 = a * f.coeff ν
  rw [Finset.sum_eq_single (PosSupport.zero M, ν)
    (fun ⟨x, y⟩ hxy hne ↦ if hx : x = PosSupport.zero M then False.elim <| hne <| Prod.ext hx <|
      Subtype.ext <| by simpa [hx, PosSupport.zero] using FormalQSeries.mem_posPairs.mp hxy
      else by simp [hx])
    fun h ↦ False.elim (h (FormalQSeries.mem_posPairs.mpr (zero_add ν.1)))]
  simp

omit [NumberField.IsTotallyReal F] in
private lemma rat_num_of_trace_mem_dual' {x : F}
    (hx : x ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
    ((Algebra.trace ℚ F x).num : ℚ) = Algebra.trace ℚ F x := by
  obtain ⟨k, hk⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mp hx 1
    (FractionalIdeal.one_mem_one _)
  rw [← (by simpa [Algebra.traceForm_apply] using hk : (k : ℚ) = Algebra.trace ℚ F x), Rat.num_intCast]

omit [NumberField.IsTotallyReal F] in
private lemma even_rat_num_add {x y : F}
    (hx : x ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (hy : y ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
    (Algebra.trace ℚ F (x + y)).num =
      (Algebra.trace ℚ F x).num + (Algebra.trace ℚ F y).num := by
  have h1 := rat_num_of_trace_mem_dual' hx; have h2 := rat_num_of_trace_mem_dual' hy
  have h12 := rat_num_of_trace_mem_dual' (Submodule.add_mem _ hx hy)
  exact Rat.intCast_injective (by push_cast; rw [h1, h2, h12, map_add])

private lemma rmEvenPhaseInt_twist_mod (ep : ExtParams P 𝔫 cl)
    (s : RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫)) (c : ℤ) (x : 𝓞 F) :
    (extEvenPhaseOrder ep : ℤ) ∣
      rmEvenPhaseInt ep (s.1, c • s.2) x - c * rmEvenPhaseInt ep s x - evConstDelta ep s c := by
  let N2 := extEvenLevel F 𝔫; let M_ev := extEvenPhaseOrder ep
  have hN2F : (N2 : F) ≠ 0 := Nat.cast_ne_zero.mpr (extEvenLevel_ne_zero F 𝔫)
  have he0 : ep.e ≠ 0 := ne_zero_of_isTotallyPositive ep.he.2.1
  have hu1_dual (t : RMLevelIndex (P.t cl) ep.e N2) :
      ((N2 : F) * ep.e) * rmLevelU1 (P.t cl) ep.e N2 t ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have h : rmLevelU1 (P.t cl) ep.e N2 t ∈ rmDualIdeal1 ep.e N2 := by
      by_cases ht : t.2 = 0
      · simp [rmLevelU1, ht]
      · simp [rmLevelU1, ht]; exact (Quotient.out t.2 : rmDualIdeal1 ep.e N2).2
    dsimp only [rmDualIdeal1] at h
    rw [Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
      FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at h
    obtain ⟨z, hz, hyz⟩ := h; rwa [hyz, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hN2F he0), one_mul]
  have hx_dual (t : RMLevelIndex (P.t cl) ep.e N2) :
      4 * (M_ev : F) * ep.e * (x : F) * rmLevelU1 (P.t cl) ep.e N2 t ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [show 4 * (M_ev : F) * ep.e * (x : F) * rmLevelU1 (P.t cl) ep.e N2 t =
        ((4 * (N2 : 𝓞 F) * (polDegree (P.t cl) ep.e : 𝓞 F) * x : 𝓞 F)) •
          (((N2 : F) * ep.e) * rmLevelU1 (P.t cl) ep.e N2 t) by
      simp only [M_ev, extEvenPhaseOrder, Algebra.smul_def, map_mul, map_natCast, map_ofNat]
      push_cast; ring]
    exact Submodule.smul_mem _ _ (hu1_dual t)
  have hu0_dual (t : RMLevelIndex (P.t cl) ep.e N2) :
      4 * (M_ev : F) * ep.e * rmLevelU0 (P.t cl) ep.e N2 t * rmLevelU1 (P.t cl) ep.e N2 t ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hu0_P : ((N2 : F) * ep.e) * rmLevelU0 (P.t cl) ep.e N2 t ∈
        (P.t cl : FractionalIdeal (𝓞 F)⁰ F) := by
      have h : rmLevelU0 (P.t cl) ep.e N2 t ∈ rmDualIdeal0 (P.t cl) ep.e N2 := by
        by_cases ht : t.1 = 0 <;> simp [rmLevelU0, ht, rmThetaLift_mem]
      dsimp only [rmDualIdeal0] at h
      rw [Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
        FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at h
      obtain ⟨p, hp, hyz⟩ := h
      rwa [hyz, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hN2F he0), one_mul]
    have h1 : (polDegree (P.t cl) ep.e : F) * ep.e⁻¹ *
        (((N2 : F) * ep.e) * rmLevelU0 (P.t cl) ep.e N2 t) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
      (polDegree_mul_inv_e_P_le (P.t cl) ep.he)
        (FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ _) hu0_P)
    have hmul : (polDegree (P.t cl) ep.e : F) * ep.e⁻¹ *
        (((N2 : F) * ep.e) * rmLevelU0 (P.t cl) ep.e N2 t) *
        (((N2 : F) * ep.e) * rmLevelU1 (P.t cl) ep.e N2 t) ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      simpa [one_mul] using FractionalIdeal.mul_mem_mul h1 (hu1_dual t)
    have hsm := (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) :
        Submodule (𝓞 F) F).smul_mem (4 : 𝓞 F) hmul
    rwa [Algebra.smul_def, map_ofNat, show 4 * ((polDegree (P.t cl) ep.e : F) * ep.e⁻¹ *
        (((N2 : F) * ep.e) * rmLevelU0 (P.t cl) ep.e N2 t) *
        (((N2 : F) * ep.e) * rmLevelU1 (P.t cl) ep.e N2 t)) =
        4 * (M_ev : F) * ep.e * rmLevelU0 (P.t cl) ep.e N2 t *
        rmLevelU1 (P.t cl) ep.e N2 t by
      dsimp only [M_ev, extEvenPhaseOrder, N2]; push_cast; field_simp [hN2F, he0]] at hsm
  have hsplit (t : RMLevelIndex (P.t cl) ep.e N2) :
      rmEvenPhaseInt ep t x =
        (Algebra.trace ℚ F (4 * (M_ev : F) * ep.e * (x : F) * rmLevelU1 (P.t cl) ep.e N2 t)).num +
        (Algebra.trace ℚ F (4 * (M_ev : F) * ep.e * rmLevelU0 (P.t cl) ep.e N2 t *
          rmLevelU1 (P.t cl) ep.e N2 t)).num := by
    dsimp only [rmEvenPhaseInt]
    rw [show 4 * (M_ev : F) * ep.e * ((x : F) + rmLevelU0 (P.t cl) ep.e N2 t) *
        rmLevelU1 (P.t cl) ep.e N2 t =
        (4 * (M_ev : F) * ep.e * (x : F) * rmLevelU1 (P.t cl) ep.e N2 t) +
        (4 * (M_ev : F) * ep.e * rmLevelU0 (P.t cl) ep.e N2 t *
          rmLevelU1 (P.t cl) ep.e N2 t) by ring]
    exact even_rat_num_add (hx_dual t) (hu0_dual t)
  have hu1_diff : rmLevelU1 (P.t cl) ep.e N2 (s.1, c • s.2) - c • rmLevelU1 (P.t cl) ep.e N2 s ∈
      rmLatIdeal1 (P.t cl) := by
    have hsub (t : RMLevelIndex (P.t cl) ep.e N2) :
        rmLevelU1 (P.t cl) ep.e N2 t - (Quotient.out t.2 : rmDualIdeal1 ep.e N2).1 ∈
          rmLatIdeal1 (P.t cl) := by
      by_cases ht : t.2 = 0
      · simp only [rmLevelU1, ht, ↓reduceIte, zero_sub, neg_mem_iff]
        exact (Submodule.Quotient.mk_eq_zero ((rmLatIdeal1 (P.t cl)).submoduleOf (rmDualIdeal1 ep.e N2))).mp
          (by rw [← ht]; exact Quotient.out_eq t.2)
      · simp only [rmLevelU1, ht, ↓reduceIte, rmDualLift1, sub_self, zero_mem]
    have hq : (Quotient.out (c • s.2) : rmDualIdeal1 ep.e N2).1 -
        c • (Quotient.out s.2 : rmDualIdeal1 ep.e N2).1 ∈ rmLatIdeal1 (P.t cl) := by
      have hmk : Submodule.Quotient.mk (Quotient.out (c • s.2)) =
          ((rmLatIdeal1 (P.t cl)).submoduleOf (rmDualIdeal1 ep.e N2)).mkQ
            (c • (Quotient.out s.2 : rmDualIdeal1 ep.e N2)) := by
        have hL : Submodule.Quotient.mk (Quotient.out (c • s.2)) = c • s.2 := Quotient.out_eq _
        have hR : ((rmLatIdeal1 (P.t cl)).submoduleOf (rmDualIdeal1 ep.e N2)).mkQ
            (c • (Quotient.out s.2 : rmDualIdeal1 ep.e N2)) = c • s.2 := by
          rw [map_zsmul]; exact congrArg (c • ·) (Quotient.out_eq s.2)
        exact hL.trans hR.symm
      exact (Submodule.Quotient.eq ((rmLatIdeal1 (P.t cl)).submoduleOf (rmDualIdeal1 ep.e N2))).mp hmk
    rw [show rmLevelU1 (P.t cl) ep.e N2 (s.1, c • s.2) - c • rmLevelU1 (P.t cl) ep.e N2 s =
        (rmLevelU1 (P.t cl) ep.e N2 (s.1, c • s.2) - (Quotient.out (c • s.2) : rmDualIdeal1 ep.e N2).1) +
        ((Quotient.out (c • s.2) : rmDualIdeal1 ep.e N2).1 - c • (Quotient.out s.2 : rmDualIdeal1 ep.e N2).1) -
        c • (rmLevelU1 (P.t cl) ep.e N2 s - (Quotient.out s.2 : rmDualIdeal1 ep.e N2).1) by
      rw [smul_sub]; abel]
    exact sub_mem (add_mem (hsub _) hq) ((rmLatIdeal1 (P.t cl)).smul_mem c (hsub s))
  have htr_mem : 4 * ep.e * (x : F) *
      (rmLevelU1 (P.t cl) ep.e N2 (s.1, c • s.2) - c • rmLevelU1 (P.t cl) ep.e N2 s) ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hlat : rmLevelU1 (P.t cl) ep.e N2 (s.1, c • s.2) - c • rmLevelU1 (P.t cl) ep.e N2 s ∈
        ((P.t cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
          FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) := by
      rw [← TauCeti.HilbertModular.coe_polarizationCoordinateIdeal]; exact hu1_diff
    have h4xe : 4 * ep.e * (x : F) ∈ (P.t cl : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [show 4 * ep.e * (x : F) = ((4 * x : 𝓞 F)) • ep.e by
        rw [Algebra.smul_def, map_mul, map_ofNat]; ring]
      exact ((P.t cl : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem _ ep.he.1
    have hm := FractionalIdeal.mul_mem_mul h4xe hlat
    rwa [← mul_assoc, mul_inv_cancel₀ (P.t cl).ne_zero, one_mul] at hm
  obtain ⟨k, hk⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mp htr_mem 1
    (FractionalIdeal.one_mem_one _)
  have hk_tr : (k : ℚ) = Algebra.trace ℚ F (4 * ep.e * (x : F) *
      (rmLevelU1 (P.t cl) ep.e N2 (s.1, c • s.2) - c • rmLevelU1 (P.t cl) ep.e N2 s)) := by
    simpa [Algebra.traceForm_apply] using hk
  have hq : (((Algebra.trace ℚ F (4 * (M_ev : F) * ep.e * (x : F) *
        rmLevelU1 (P.t cl) ep.e N2 (s.1, c • s.2))).num -
      c * (Algebra.trace ℚ F (4 * (M_ev : F) * ep.e * (x : F) *
        rmLevelU1 (P.t cl) ep.e N2 s)).num : ℤ) : ℚ) = (M_ev : ℚ) * (k : ℚ) := by
    push_cast [rat_num_of_trace_mem_dual' (hx_dual (s.1, c • s.2)), rat_num_of_trace_mem_dual' (hx_dual s)]
    rw [hk_tr, ← smul_eq_mul (M_ev : ℚ), ← map_smul (Algebra.trace ℚ F),
      show (c : ℚ) * Algebra.trace ℚ F (4 * (M_ev : F) * ep.e * (x : F) *
        rmLevelU1 (P.t cl) ep.e N2 s) =
        Algebra.trace ℚ F ((c : F) * (4 * (M_ev : F) * ep.e * (x : F) *
          rmLevelU1 (P.t cl) ep.e N2 s)) from by
        rw [← zsmul_eq_mul, ← map_zsmul (Algebra.trace ℚ F), zsmul_eq_mul], ← map_sub]
    congr 1; simp only [Algebra.smul_def, eq_intCast]; push_cast; ring
  have hz : (Algebra.trace ℚ F (4 * (M_ev : F) * ep.e * (x : F) *
        rmLevelU1 (P.t cl) ep.e N2 (s.1, c • s.2))).num -
      c * (Algebra.trace ℚ F (4 * (M_ev : F) * ep.e * (x : F) *
        rmLevelU1 (P.t cl) ep.e N2 s)).num = (M_ev : ℤ) * k :=
    Rat.intCast_injective (by simpa [Int.cast_mul] using hq)
  refine ⟨k, ?_⟩
  rw [hsplit (s.1, c • s.2), hsplit s]
  change _ = (M_ev : ℤ) * k; dsimp only [evConstDelta]
  have hu0_eq : rmLevelU0 (P.t cl) ep.e N2 (s.1, c • s.2) = rmLevelU0 (P.t cl) ep.e N2 s := rfl
  rw [hu0_eq]; linear_combination hz

theorem rmExtCoordQSeries_gal (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ)) (j : ExtIndex ep) :
    TateCuspData.mapFormalQSeries (ringOfIntegersAlgEquiv σ).toRingHom
        (rmExtCoordQSeries ep j (ζ_aug_ext ep) (ζ_ev_ext ep) (ζ_sep_ext ep)) =
      ((galPhaseUnit ep σ j : O_ext ep)) •
        rmExtCoordQSeries ep (galIndexPerm ep σ j) (ζ_aug_ext ep) (ζ_ev_ext ep) (ζ_sep_ext ep) := by
  let σ_O := (ringOfIntegersAlgEquiv σ).toRingHom
  let c : ℤ := (galCycloChar ep σ : ℤ)
  have hσ_aug : Units.map σ_O.toMonoidHom (ζ_aug_ext ep) = (ζ_aug_ext ep) ^ c := Units.ext <| by
    simpa [σ_O, c, zpow_natCast] using galCycloChar_pow ep σ (augOrder_dvd_m_ext ep) (zeta_aug_order_eq ep)
  have hσ_ev : Units.map σ_O.toMonoidHom (ζ_ev_ext ep) = (ζ_ev_ext ep) ^ c := Units.ext <| by
    simpa [σ_O, c, zpow_natCast] using galCycloChar_pow ep σ (extEvenPhaseOrder_dvd_m_ext ep) (zeta_ev_order_eq ep)
  have hσ_sep : Units.map σ_O.toMonoidHom (ζ_sep_ext ep) = (ζ_sep_ext ep) ^ c := Units.ext <| by
    simpa [σ_O, c, zpow_natCast] using galCycloChar_pow ep σ (extSepPhaseOrder_dvd_m_ext ep) (zeta_sep_order_eq ep)
  rw [rmExtCoordQSeries_map, hσ_aug, hσ_ev, hσ_sep]
  rcases j with (s | ⟨⟩) | s | p
  · have h_base : rmLevelThetaNullQSeries (P.t cl) ep.he odd_one ep.hr' s ((ζ_aug_ext ep) ^ c) =
        ((ζ_aug_ext ep ^ (-augConstDelta ep s c) : (O_ext ep)ˣ) : O_ext ep) •
          rmLevelThetaNullQSeries (P.t cl) ep.he odd_one ep.hr' (s.1, c • s.2) (ζ_aug_ext ep) := by
      refine FormalQSeries.ext (funext fun ν ↦ ?_)
      rw [constHom_mul_coeff]
      change ∑ x ∈ (finite_rmLevelQuadExp_fiber (P.t cl) ep.he.2.1 one_ne_zero s ν.1).toFinset, _ =
        ((ζ_aug_ext ep ^ (-augConstDelta ep s c) : (O_ext ep)ˣ) : O_ext ep) *
          ∑ x ∈ (finite_rmLevelQuadExp_fiber (P.t cl) ep.he.2.1 one_ne_zero (s.1, c • s.2) ν.1).toFinset, _
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      obtain ⟨q, hq⟩ := rmLevelPhaseInt_twist_x_mod_card (P.t cl) ep.he odd_one ep.hr' s c x
      let M := Nat.card (RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1))
      have hphase : rmLevelPhaseInt (P.t cl) ep.e 1 ep.r' (s.1, c • s.2) x =
          c * rmLevelPhaseInt (P.t cl) ep.e 1 ep.r' s x + augConstDelta ep s c + (M : ℤ) * q := by
        dsimp only [rmLevelPhaseInt, augConstDelta, M]; linear_combination hq
      have hpow : (ζ_aug_ext ep) ^ rmLevelPhaseInt (P.t cl) ep.e 1 ep.r' (s.1, c • s.2) x =
          (ζ_aug_ext ep ^ augConstDelta ep s c) *
            ((ζ_aug_ext ep ^ c) ^ rmLevelPhaseInt (P.t cl) ep.e 1 ep.r' s x) := by
        dsimp only [M] at hphase
        rw [hphase, zpow_add, zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast,
          zeta_aug_order_eq ep, one_zpow, mul_one, mul_comm]
      exact congrArg Units.val (show ((ζ_aug_ext ep ^ c) ^ rmLevelPhaseInt (P.t cl) ep.e 1 ep.r' s x) =
          (ζ_aug_ext ep ^ (-augConstDelta ep s c)) *
            (ζ_aug_ext ep ^ rmLevelPhaseInt (P.t cl) ep.e 1 ep.r' (s.1, c • s.2) x) by
        rw [hpow, ← mul_assoc, zpow_neg, inv_mul_cancel, one_mul])
    have hsm1 : rmThetaQLatticeToAug (P.t cl) ep.he odd_one ep.hr' (O_ext ep)
        (((ζ_aug_ext ep ^ (-augConstDelta ep s c) : (O_ext ep)ˣ) : O_ext ep) •
          rmLevelThetaNullQSeries (P.t cl) ep.he odd_one ep.hr' (s.1, c • s.2) (ζ_aug_ext ep)) =
        ((ζ_aug_ext ep ^ (-augConstDelta ep s c) : (O_ext ep)ˣ) : O_ext ep) •
          rmThetaQLatticeToAug (P.t cl) ep.he odd_one ep.hr' (O_ext ep)
            (rmLevelThetaNullQSeries (P.t cl) ep.he odd_one ep.hr' (s.1, c • s.2) (ζ_aug_ext ep)) :=
      formalQSeriesOfLe_smul _ _ _
    have hpow_aug := congrArg (fun x ↦ (formalQSeriesOfLe (rmAugQLattice_le_rmExtQLattice ep) (O_ext ep)
        (rmThetaQLatticeToAug (P.t cl) ep.he odd_one ep.hr' (O_ext ep) x)) ^ (4 * 2 ^ Module.finrank ℚ F)) h_base
    have hperm_inl : galIndexPerm ep σ (Sum.inl (Sum.inl s)) = Sum.inl (Sum.inl (s.1, c • s.2)) := rfl
    rw [hperm_inl]
    dsimp only [rmExtCoordQSeries, rmAugNullNumQSeries]
    rw [map_pow, map_pow, hpow_aug, hsm1, formalQSeriesOfLe_smul, pow_smul_unit]
    have hunit : (ζ_aug_ext ep ^ (-augConstDelta ep s c)) ^ (4 * 2 ^ Module.finrank ℚ F) =
        galPhaseUnit ep σ (Sum.inl (Sum.inl s)) := by
      dsimp only [galPhaseUnit]; rw [← zpow_natCast, ← zpow_mul]; congr 1; push_cast [c]; ring
    rw [hunit]
  · have hperm_e0 : galIndexPerm ep σ (Sum.inl (Sum.inr ())) = Sum.inl (Sum.inr ()) := rfl
    rw [hperm_e0, galPhaseUnit_augE0, Units.val_one, one_smul]; rfl
  · have h_base : rmEvenThetaBaseQSeries ep s ((ζ_ev_ext ep) ^ c) =
        ((ζ_ev_ext ep ^ (-evConstDelta ep s c) : (O_ext ep)ˣ) : O_ext ep) •
          rmEvenThetaBaseQSeries ep (s.1, c • s.2) (ζ_ev_ext ep) := by
      refine FormalQSeries.ext (funext fun ν ↦ ?_)
      rw [constHom_mul_coeff]
      change ∑ x ∈ (finite_rmEvenQuadExp_fiber ep s ν.1).toFinset, _ =
        ((ζ_ev_ext ep ^ (-evConstDelta ep s c) : (O_ext ep)ˣ) : O_ext ep) *
          ∑ x ∈ (finite_rmEvenQuadExp_fiber ep (s.1, c • s.2) ν.1).toFinset, _
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      obtain ⟨q, hq⟩ := rmEvenPhaseInt_twist_mod ep s c x
      have hphase : rmEvenPhaseInt ep (s.1, c • s.2) x =
          c * rmEvenPhaseInt ep s x + evConstDelta ep s c + (extEvenPhaseOrder ep : ℤ) * q := by
        linear_combination hq
      have hpow : (ζ_ev_ext ep) ^ rmEvenPhaseInt ep (s.1, c • s.2) x =
          (ζ_ev_ext ep ^ evConstDelta ep s c) * ((ζ_ev_ext ep ^ c) ^ rmEvenPhaseInt ep s x) := by
        rw [hphase, zpow_add, zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast,
          zeta_ev_order_eq ep, one_zpow, mul_one, mul_comm]
      exact congrArg Units.val (show ((ζ_ev_ext ep ^ c) ^ rmEvenPhaseInt ep s x) =
          (ζ_ev_ext ep ^ (-evConstDelta ep s c)) * (ζ_ev_ext ep ^ rmEvenPhaseInt ep (s.1, c • s.2) x) by
        rw [hpow, ← mul_assoc, zpow_neg, inv_mul_cancel, one_mul])
    have hpow_ev := congrArg (fun x ↦ (formalQSeriesOfLe (rmEvenQLattice_le_rmExtQLattice ep) (O_ext ep) x) ^
        (4 * 2 ^ Module.finrank ℚ F)) h_base
    have hperm_inr : galIndexPerm ep σ (Sum.inr (Sum.inl s)) = Sum.inr (Sum.inl (s.1, c • s.2)) := rfl
    rw [hperm_inr]
    change (formalQSeriesOfLe (rmEvenQLattice_le_rmExtQLattice ep) (O_ext ep)
        (rmEvenThetaBaseQSeries ep s (ζ_ev_ext ep ^ c))) ^ (4 * 2 ^ Module.finrank ℚ F) = _
    rw [hpow_ev, formalQSeriesOfLe_smul, pow_smul_unit]
    have hunit : (ζ_ev_ext ep ^ (-evConstDelta ep s c)) ^ (4 * 2 ^ Module.finrank ℚ F) =
        galPhaseUnit ep σ (Sum.inr (Sum.inl s)) := by
      dsimp only [galPhaseUnit]; rw [← zpow_natCast, ← zpow_mul]; congr 1; push_cast [c]; ring
    rw [hunit]; dsimp only [rmExtCoordQSeries]
  · have hperm_sep : galIndexPerm ep σ (Sum.inr (Sum.inr p)) =
        Sum.inr (Sum.inr (twistLevelPair p.1 c, twistLevelPair p.2 c)) := rfl
    rw [hperm_sep]
    dsimp only [rmExtCoordQSeries]
    rw [rmSepThetaBaseQSeries_gal ep p.1 c, rmSepThetaBaseQSeries_gal ep p.2 c,
      formalQSeriesOfLe_smul, formalQSeriesOfLe_smul, pow_smul_unit,
      smul_mul_assoc, mul_smul_comm, smul_smul]
    have hunit : (ζ_sep_ext ep ^ (-sepBaseConstDelta ep p.1 c) *
        (ζ_sep_ext ep ^ (-sepBaseConstDelta ep p.2 c)) ^ (4 * 2 ^ Module.finrank ℚ F - 1) : (O_ext ep)ˣ) =
        galPhaseUnit ep σ (Sum.inr (Sum.inr p)) := by
      dsimp only [galPhaseUnit]
      rw [← zpow_natCast, ← zpow_mul, ← zpow_add]; congr 1; dsimp only [c]; ring
    exact congrArg (· • _) (congrArg Units.val hunit)

theorem rmExtDenomQSeries_gal_fixed (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ)) :
    TateCuspData.mapFormalQSeries (ringOfIntegersAlgEquiv σ).toRingHom
        (rmExtDenomQSeries ep (ζ_aug_ext ep) (ζ_ev_ext ep) (ζ_sep_ext ep)) =
      rmExtDenomQSeries ep (ζ_aug_ext ep) (ζ_ev_ext ep) (ζ_sep_ext ep) := by
  have h := rmExtCoordQSeries_gal ep σ (Sum.inl (Sum.inl 0))
  have hperm : galIndexPerm ep σ (Sum.inl (Sum.inl 0)) = Sum.inl (Sum.inl 0) :=
    congrArg (fun x ↦ Sum.inl (Sum.inl x)) (Prod.ext rfl (by
      change (galCycloChar ep σ : ℤ) • (0 : RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1)).2 = 0
      exact smul_zero _))
  rw [hperm, galPhaseUnit_denom, Units.val_one, one_smul] at h
  exact h

theorem rmExtRatioQSeries_gal (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ)) (j : ExtIndex ep) :
    TateCuspData.mapFormalQSeries (ringOfIntegersAlgEquiv σ).toRingHom
        (rmExtRatioQSeries ep j (ζ_aug_ext ep) (ζ_ev_ext ep) (ζ_sep_ext ep)) =
      ((galPhaseUnit ep σ j : O_ext ep)) •
        rmExtRatioQSeries ep (galIndexPerm ep σ j) (ζ_aug_ext ep) (ζ_ev_ext ep) (ζ_sep_ext ep) := by
  have hden := rmExtDenomQSeries_gal_fixed ep σ
  have hinv : TateCuspData.mapFormalQSeries (M := rmExtQLattice ep) (ringOfIntegersAlgEquiv σ).toRingHom
      ↑((isUnit_rmExtDenomQSeries ep (ζ_aug_ext ep) (ζ_ev_ext ep) (ζ_sep_ext ep)).unit⁻¹) =
      ↑((isUnit_rmExtDenomQSeries ep (ζ_aug_ext ep) (ζ_ev_ext ep) (ζ_sep_ext ep)).unit⁻¹) := by
    have hmul : TateCuspData.mapFormalQSeries (M := rmExtQLattice ep) (ringOfIntegersAlgEquiv σ).toRingHom
          ↑((isUnit_rmExtDenomQSeries ep (ζ_aug_ext ep) (ζ_ev_ext ep) (ζ_sep_ext ep)).unit⁻¹) *
        rmExtDenomQSeries ep (ζ_aug_ext ep) (ζ_ev_ext ep) (ζ_sep_ext ep) = 1 := by
      conv_lhs => rhs; rw [← hden]
      rw [← map_mul, (isUnit_rmExtDenomQSeries ep (ζ_aug_ext ep) (ζ_ev_ext ep) (ζ_sep_ext ep)).val_inv_mul, map_one]
    exact (isUnit_rmExtDenomQSeries ep (ζ_aug_ext ep) (ζ_ev_ext ep) (ζ_sep_ext ep)).mul_right_cancel
      (hmul.trans (isUnit_rmExtDenomQSeries ep (ζ_aug_ext ep) (ζ_ev_ext ep) (ζ_sep_ext ep)).val_inv_mul.symm)
  dsimp only [rmExtRatioQSeries]
  rw [map_mul, rmExtCoordQSeries_gal, hinv, smul_mul_assoc]

end PhaseUnitAndReciprocity

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
