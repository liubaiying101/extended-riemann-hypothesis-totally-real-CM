module

public import Lib.HilbertModularForms.Geometry.Engine.FormalRingQ0Lat
public import Lib.HilbertModularForms.Geometry.Engine.RMTateAugCuspSeries
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.BruhatThetaQSeries
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExpParams
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.StabMinorInvariance
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExpFrac
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.BruhatThetaZDeriv
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.MinorCrossRel
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Helpers for Exact Single-Poisson Minor `q`-Series (`ExactTightenedMinorAux`)

1. `automorphyFactor_one_mul_bruhatAutomorphy_sq`: shows `automorphyFactor 1 γ τ * bruhatAutomorphy ^ 2`
   is independent of `τ`.
2. `exists_bruhat_theta0_qSeries`: Bruhat `q`-series on `cp.M_big` for `bruhatAutomorphy⁻¹ * θ₀(γ' • τ, 0)`.
3. `mapFormalQSeries_formalQSeriesOfLe`, `formalQSeries_lift_of_le_map`, `mapFormalQSeries_comp_apply`.
4. `int_dvd_of_mem_span_irreducible_oUnr`: residue characteristic `p` for `U.S.OUnr`.
5. `exists_lift_formalRingQ0Lat_of_stab`: lifts an `OGlob`-coefficient `q`-series into `FormalRingQ0Lat`
   from `ℂ`-level unit invariance and lattice support.
-/

@[expose] public section

noncomputable section

open Complex FractionalIdeal IsLocalRing NumberField NumberField.InfinitePlace TauCeti
  TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison

section Aux

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

private lemma cpow_half_sq {z : ℂ} (hz : z ≠ 0) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  rw [Complex.cpow_def_of_ne_zero hz, ← Complex.exp_natCast_mul, Nat.cast_ofNat,
    show (2 : ℂ) * (Complex.log z * (1 / 2)) = Complex.log z by ring, Complex.exp_log hz]

/-- `automorphyFactor 1 γ τ * (bruhatAutomorphy hγ hα τ) ^ 2` is independent of `τ`. -/
lemma automorphyFactor_one_mul_bruhatAutomorphy_sq {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    (hα : (γ : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0) (τ : HilbertHalfSpace F) :
    automorphyFactor 1 γ τ * (bruhatAutomorphy hγ hα τ) ^ 2 =
      detNormFactor 1 γ *
        ∏ w : InfinitePlace F, (realEmb w ((γ : Matrix (Fin 2) (Fin 2) F) 0 0 / (γ.det : F)) : ℂ) := by
  let a := (γ : Matrix (Fin 2) (Fin 2) F) 0 0
  let b := (γ : Matrix (Fin 2) (Fin 2) F) 0 1
  let c := (γ : Matrix (Fin 2) (Fin 2) F) 1 0
  let d := (γ : Matrix (Fin 2) (Fin 2) F) 1 1
  let Δ : F := (γ.det : F)
  have hs := isTotallyPositive_div (NumberField.isTotallyPositive_sq hα) (mem_GL2Plus_iff.mp hγ)
  rw [automorphyFactor, bruhatAutomorphy, ← Finset.prod_pow, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1; refine Finset.prod_congr rfl fun w _ ↦ ?_
  set aw : ℂ := (realEmb w a : ℂ)
  set bw : ℂ := (realEmb w b : ℂ)
  set cw : ℂ := (realEmb w c : ℂ)
  set dw : ℂ := (realEmb w d : ℂ)
  set Δw : ℂ := (realEmb w Δ : ℂ)
  have haC : aw ≠ 0 := Complex.ofReal_ne_zero.mpr ((_root_.map_ne_zero _).mpr hα)
  have hΔC : Δw ≠ 0 := Complex.ofReal_ne_zero.mpr ((_root_.map_ne_zero _).mpr γ.det.ne_zero)
  have hden_ne : UpperHalfPlane.denom (toGLReal w γ) (τ w) ≠ 0 := UpperHalfPlane.denom_ne_zero _ _
  have hden_eq : UpperHalfPlane.denom (toGLReal w γ) (τ w) = cw * (τ w : ℂ) + dw := rfl
  have hΔ_eq : Δw = aw * dw - bw * cw := by
    have hF : Δ = a * d - b * c := by
      rw [show Δ = (γ : Matrix (Fin 2) (Fin 2) F).det from Matrix.GeneralLinearGroup.val_det_apply γ,
        Matrix.det_fin_two]
    dsimp only [Δw, aw, bw, cw, dw]; rw [hF, map_sub, map_mul, map_mul,
      Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul]
  have hinner : (realEmb w (c / a) : ℂ) *
      (((borelMat (a ^ 2 / Δ) (a * b / Δ) (ne_zero_of_isTotallyPositive hs) • τ) w : UpperHalfPlane) : ℂ) + 1 =
      (realEmb w (a / Δ) : ℂ) * UpperHalfPlane.denom (toGLReal w γ) (τ w) := by
    rw [borelMat_smul_coe hs, hden_eq]
    simp only [map_div₀, map_pow, map_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_mul]
    change cw / aw * (aw ^ 2 / Δw * (τ w : ℂ) + aw * bw / Δw) + 1 = aw / Δw * (cw * (τ w : ℂ) + dw)
    field_simp [haC, hΔC]
    linear_combination hΔ_eq
  have hinner_ne : (realEmb w (a / Δ) : ℂ) * UpperHalfPlane.denom (toGLReal w γ) (τ w) ≠ 0 :=
    mul_ne_zero (by rw [map_div₀, Complex.ofReal_div]; exact div_ne_zero haC hΔC) hden_ne
  change (UpperHalfPlane.denom (toGLReal w γ) (τ w)) ^ (-1 : ℤ) *
    (((realEmb w (c / a) : ℂ) *
      (((borelMat (a ^ 2 / Δ) (a * b / Δ) (ne_zero_of_isTotallyPositive hs) • τ) w : UpperHalfPlane) : ℂ) + 1) ^
      (1 / 2 : ℂ)) ^ 2 = (realEmb w (a / Δ) : ℂ)
  rw [hinner, cpow_half_sq hinner_ne, zpow_neg_one, mul_left_comm, inv_mul_cancel₀ hden_ne, mul_one]

/-- Bruhat `q`-series on `cp.M_big` converging to `bruhatAutomorphy⁻¹ * θ₀(γ' • τ, 0)`. -/
lemma exists_bruhat_theta0_qSeries {M : S7CommonGlobalModels P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {c₀ : NarrowClassGroup F} {g : GL (Fin 2) F} (hg_gl2 : g ∈ GL2Plus F)
    (cp : OrbitCuspParams M 𝔫 c₀ g) (k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    let c_k := orbitClass 𝔫 c₀ k.2
    let γ' := E12 (cp.m_shift k) * (orbitElem M 𝔫 c₀ k.1 k.2 * g)
    have hγ' : γ' ∈ GL2Plus F :=
      mul_mem (E12_mem_GL2Plus _) (mul_mem (orbitElem_mem_GL2Plus M 𝔫 c₀ k.1 k.2) hg_gl2)
    ∃ Q₀ : FormalQSeries F cp.M_big ℂ,
      IsConvergentQSeries Q₀ fun τ ↦
        (bruhatAutomorphy hγ' (cp.hγ'_00 k) τ)⁻¹ *
          rmLevelThetaCoord (P.t c_k) (M.e c_k) 1 (M.r c_k) (γ' • τ) 0 0 := by
  classical
  intro c_k γ' hγ'
  let e := M.e c_k; let r := M.r c_k; let he := M.he c_k; let hr := M.hr c_k
  have hα : (γ' : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0 := cp.hγ'_00 k
  let ce := (γ' : Matrix (Fin 2) (Fin 2) F) 1 0 / (γ' : Matrix (Fin 2) (Fin 2) F) 0 0
  let sb := (γ' : Matrix (Fin 2) (Fin 2) F) 0 0 ^ 2 / (γ'.det : F)
  let tb := (γ' : Matrix (Fin 2) (Fin 2) F) 0 0 * (γ' : Matrix (Fin 2) (Fin 2) F) 0 1 / (γ'.det : F)
  have hsb : NumberField.IsTotallyPositive sb :=
    isTotallyPositive_div (NumberField.isTotallyPositive_sq hα) (mem_GL2Plus_iff.mp hγ')
  have : Finite (𝓞 F ⧸ Ideal.span {(cp.M₀ : 𝓞 F)}) :=
    Nat.finite_of_card_ne_zero (by
      rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
      exact Ideal.absNorm_eq_zero_iff.not.mpr
        (mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr cp.hM0.ne')))
  let : Fintype (𝓞 F ⧸ Ideal.span {(cp.M₀ : 𝓞 F)}) := Fintype.ofFinite _
  have : Finite (𝓞 F ⧸ Ideal.span {(cp.M_W : 𝓞 F)}) :=
    Nat.finite_of_card_ne_zero (by
      rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
      exact Ideal.absNorm_eq_zero_iff.not.mpr
        (mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr cp.hMW.ne')))
  let : Fintype (𝓞 F ⧸ Ideal.span {(cp.M_W : 𝓞 F)}) := Fintype.ofFinite _
  have : Finite (dualOneZ F ⧸ dualOneMulSubmod F cp.M_W) := finite_dualOne_quot F cp.hMW
  let : Fintype (dualOneZ F ⧸ dualOneMulSubmod F cp.M_W) := Fintype.ofFinite _
  have hU1_0 : rmLevelU1 (P.t c_k) e (r ^ M.i c_k * (r * r * 1)) 0 = 0 := by simp [rmLevelU1]
  have hU1_s0 : rmLevelU1 (P.t c_k) e (r * r * 1) 0 = 0 := by simp [rmLevelU1]
  have hc1_1 : (cp.M_W : F) ^ 2 * ce * ((2 * ((1 : ℕ) : F) * e)⁻¹) * (1 : F) ∈
      (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹ := by
    have h := cp.hc1 k 1; dsimp only at h; rw [Nat.cast_one, one_mul] at h; rwa [Nat.cast_one]
  have hcc_0 (r₀ : dualOneZ F) :
      ((r₀ : F) - ((1 : ℕ) : F) * e * (0 : F)) * (cp.M_W : F) * ce * (((1 : ℕ) : F) * e)⁻¹ ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) *
          (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹ := by
    have h := cp.hlev_hc_cross k 1 0 0 r₀; dsimp only at h
    change ((r₀ : F) - ((1 : ℕ) : F) * e * ((r : F) *
      (rmLevelU1 (P.t c_k) e (r ^ M.i c_k * (r * r * 1)) 0 +
        rmLevelU1 (P.t c_k) e (r * r * 1) 0))) * _ * _ * _ ∈ _ at h
    rw [hU1_0, hU1_s0, zero_add, mul_zero, Nat.cast_one, one_mul, one_mul] at h
    rwa [Nat.cast_one, one_mul]
  let Q₀_L := e21ThetaQSeries e he.2.1 1 cp.M_W one_ne_zero 0 0 ce (cp.M_L k)
  refine ⟨borelQSeriesHom hsb tb (cp.hMs k) Q₀_L, ?_⟩
  have hc1 := isConvergentQSeries_e21ThetaQSeries he.2.1 one_ne_zero cp.hM0 cp.hMW (cp.hm_le k)
    (by rw [mul_zero, mul_zero]; exact Submodule.zero_mem _) hc1_1 hcc_0
    (by rw [mul_zero]; exact Submodule.zero_mem _)
  have hc2 := isConvergentQSeries_borelQSeriesHom hsb tb (cp.hMs k) hc1
  intro τ; obtain ⟨hs, hh⟩ := hc2 τ; refine ⟨hs, ?_⟩
  have hθ0_eq : rmLevelThetaCoord (P.t c_k) e 1 r (γ' • τ) 0 0 = rmThetaAb e 1 0 0 (γ' • τ) := by
    rw [rmLevelThetaCoord_zero_zero_eq_rmThetaAb (P.t c_k) he odd_one hr 0 (γ' • τ),
      rmShiftPhase_zero_zero, one_mul]; simp [rmLevelU0, rmLevelU1, e]
  have hsm : γ' • τ = E21 ce • (borelMat sb tb (ne_zero_of_isTotallyPositive hsb) • τ) :=
    gl2_smul_eq_e21_borel hγ' hα τ
  dsimp only [e, r] at hθ0_eq ⊢; rw [hθ0_eq, hsm]; exact hh

lemma mapFormalQSeries_formalQSeriesOfLe {M₁ M₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hM : (M₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ M₂) {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (q : FormalQSeries F M₁ R) :
    TateCuspData.mapFormalQSeries f (formalQSeriesOfLe hM R q) =
      formalQSeriesOfLe hM S (TateCuspData.mapFormalQSeries f q) := by
  classical
  apply FormalQSeries.ext; funext ν
  change f (if h : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) then q.coeff ⟨ν.1, h, ν.2.2⟩ else 0) =
    if h : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) then f (q.coeff ⟨ν.1, h, ν.2.2⟩) else 0
  split_ifs <;> simp

lemma formalQSeries_lift_of_le_map {M₁ M₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hM : (M₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ M₂) {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Injective f)
    (q_S : FormalQSeries F M₁ S) (w : FormalQSeries F M₂ R)
    (heq : formalQSeriesOfLe hM S q_S = TateCuspData.mapFormalQSeries f w) :
    ∃ q_R : FormalQSeries F M₁ R,
      TateCuspData.mapFormalQSeries f q_R = q_S ∧ formalQSeriesOfLe hM R q_R = w := by
  classical
  let q_R : FormalQSeries F M₁ R := ⟨fun ν ↦ w.coeff ⟨ν.1, hM ν.2.1, ν.2.2⟩⟩
  have hm : TateCuspData.mapFormalQSeries f q_R = q_S := by
    apply FormalQSeries.ext; funext ν
    have hν := congrArg (fun q ↦ q.coeff ⟨ν.1, hM ν.2.1, ν.2.2⟩) heq
    change (if h : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) then q_S.coeff ⟨ν.1, h, ν.2.2⟩ else 0) =
      f (w.coeff ⟨ν.1, hM ν.2.1, ν.2.2⟩) at hν
    rw [dite_eq_left ν.2.1] at hν
    exact hν.symm
  refine ⟨q_R, hm, mapFormalQSeries_injective_optc hf ?_⟩
  rw [mapFormalQSeries_formalQSeriesOfLe, hm, heq]

lemma mapFormalQSeries_comp_apply {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) (q : FormalQSeries F M R) :
    TateCuspData.mapFormalQSeries g (TateCuspData.mapFormalQSeries f q) =
      TateCuspData.mapFormalQSeries (g.comp f) q :=
  FormalQSeries.ext (funext fun _ ↦ rfl)

lemma int_dvd_of_mem_span_irreducible_oUnr (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (ϖ : U.S.OUnr) (hϖ : Irreducible ϖ) {z : ℤ}
    (hz : (z : U.S.OUnr) ∈ Ideal.span {ϖ}) : (p : ℤ) ∣ z := by
  have hmax : maximalIdeal U.S.OUnr = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  rw [← hmax] at hz
  have hp1 : (p : U.S.RLoc) ∈ maximalIdeal U.S.RLoc := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, ← map_natCast (algebraMap U.G.OGlob U.S.RLoc)]
    exact Ideal.mem_map_of_mem _ U.S.hp_mem
  have hp_mem : (p : U.S.OUnr) ∈ maximalIdeal U.S.OUnr := by
    rw [AdicCompletion.maximalIdeal_eq_map (R := U.S.RLoc),
      ← map_natCast (algebraMap U.S.RLoc U.S.OUnr)]
    exact Ideal.mem_map_of_mem _ hp1
  by_contra hndvd
  have hcop : Int.gcd (p : ℤ) z = 1 := by
    rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd _
        (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left (p : ℤ) z)) with h1 | hp
    · exact h1
    · exact absurd (hp ▸ Int.gcd_dvd_right (p : ℤ) z) hndvd
  have hbez : (1 : ℤ) = (p : ℤ) * Int.gcdA (p : ℤ) z + z * Int.gcdB (p : ℤ) z := by
    have := Int.gcd_eq_gcd_ab (p : ℤ) z; rwa [hcop, Nat.cast_one] at this
  have h1 : (1 : U.S.OUnr) ∈ maximalIdeal U.S.OUnr := by
    have hc := congrArg (Int.cast (R := U.S.OUnr)) hbez
    rw [Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast] at hc
    rw [hc]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp_mem) (Ideal.mul_mem_right _ _ hz)
  exact (IsLocalRing.maximalIdeal.isMaximal U.S.OUnr).ne_top
    (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)

lemma lift_formalRingQ0Lat_of_map {R O' S : Type} [CommRing R] [CommRing O'] [CommRing S]
    (toO' : R →+* O') (ι : R →+* S) (hι : Function.Injective ι)
    {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {L₀ L : Submodule ℤ F}
    (hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ)
    (hL₀ : L₀ ≤ L) {U_grp : Subgroup (𝓞 F)ˣ}
    (hU : U_grp ≤ NumberField.totallyPositiveIntegerUnits (K := F))
    (hUL : ∀ u ∈ U_grp, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L)
    (q_g : FormalQSeries F M_hi R)
    (hU_q : ∀ u : U_grp,
      FormalQSeries.smulUnit u.1 (hU u.2) (TateCuspData.mapFormalQSeries ι q_g) =
        TateCuspData.mapFormalQSeries ι q_g)
    (hL_q : ∀ ν : PosSupport M_hi, ν.1 ∉ L₀ → (TateCuspData.mapFormalQSeries ι q_g).coeff ν = 0) :
    ∃ t : FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O',
      t.1.1 = TateCuspData.mapFormalQSeries toO' q_g := by
  refine ⟨⟨⟨TateCuspData.mapFormalQSeries toO' q_g, fun u ↦ ?_⟩, fun ν hν ↦ ?_⟩, rfl⟩
  · have hqg : FormalQSeries.smulUnit u.1 (hU u.2) q_g = q_g :=
      mapFormalQSeries_injective_optc hι ((mapFormalQSeries_smulUnit ι _ _ q_g).trans (hU_q u))
    rw [← mapFormalQSeries_smulUnit, hqg]
  · have h0 : q_g.coeff ν = 0 := hι ((hL_q ν fun h ↦ hν (hL₀ h)).trans (map_zero _).symm)
    change toO' (q_g.coeff ν) = 0; rw [h0, map_zero]

end Aux

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison
