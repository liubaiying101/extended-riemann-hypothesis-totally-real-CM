module

public import Lib.HilbertModularForms.Analytic.HalfSpace
import Lib.Adelic.Adeles.Basic
import Lib.DeligneRibet.GlobalProofs.TotallyRealFieldDenseEmbeddings
import Lib.DeligneRibet.GlobalProofs.UnitLogLatticeBoundedTranslate
import Lib.HilbertModularForms.Geometry.Compactification.DualPosBasis
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.MinNormThetaPower
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.NormFiltration
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Coprime Totally-Positive `ε`-Net on the Positive Torus (`M2a`)

Constructs, for any finite-index totally positive unit subgroup `U ≤ (𝓞 F)ˣ_+`, totally positive
`e : F`, nonzero `D : ℕ`, and `ε > 0`, a finite family `a : Fin K → 𝓞 F` of totally positive
integers whose norms are coprime to `D` (`Nat.Coprime (Algebra.norm ℤ (a j)).natAbs D`) and whose
rays `[e · (a j)²]` form a multiplicative `ε`-net in `ℝ_{>0}^g / (ℝ_{>0} · U)`.

Also proves positive-rational scale invariance (`rayApprox_pos_rat_mul`).
-/

@[expose] public section

noncomputable section

open NumberField
open Lib.HilbertModularForms.Geometry.Compactification
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts

section TorusEpsNet

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Multiplicative `ε`-approximation of rays `μ` and `ν` in `ℝ_{>0}^g`. -/
def RayApprox (ε : ℝ) (μ ν : F) : Prop :=
  let t := ((∏ w : InfinitePlace F, realEmb w μ) /
            (∏ w : InfinitePlace F, realEmb w ν)) ^
              (1 / (Fintype.card (InfinitePlace F) : ℝ))
  ∀ w : InfinitePlace F,
    (1 - ε) * t ≤ realEmb w μ / realEmb w ν ∧
    realEmb w μ / realEmb w ν ≤ (1 + ε) * t

/-- `RayApprox` is invariant under positive rational scaling of `μ`. -/
theorem rayApprox_pos_rat_mul {ε : ℝ} {μ ν : F} {c : ℚ} (hc : 0 < c)
    (h : RayApprox ε μ ν) (hμ : NumberField.IsTotallyPositive μ)
    (hν : NumberField.IsTotallyPositive ν) :
    RayApprox ε ((c : F) * μ) ν := by
  dsimp only [RayApprox] at h ⊢
  let g : ℕ := Fintype.card (InfinitePlace F)
  have hg_pos : (0 : ℝ) < g := by
    dsimp only [g]; rw [card_infinitePlace_eq_finrank]
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hreal_c (w : InfinitePlace F) : realEmb w (c : F) = (c : ℝ) := map_ratCast (realEmb w) c
  have hprod_c : ∏ w : InfinitePlace F, realEmb w ((c : F) * μ) =
      (c : ℝ) ^ g * ∏ w : InfinitePlace F, realEmb w μ := by
    simp_rw [map_mul, hreal_c, Finset.prod_mul_distrib, Finset.prod_const]; rfl
  have hμ_pos : 0 < ∏ w : InfinitePlace F, realEmb w μ :=
    Finset.prod_pos fun w _ ↦ NumberField.isTotallyPositive_iff.mp hμ w (IsTotallyReal.isReal w)
  have hν_pos : 0 < ∏ w : InfinitePlace F, realEmb w ν :=
    Finset.prod_pos fun w _ ↦ NumberField.isTotallyPositive_iff.mp hν w (IsTotallyReal.isReal w)
  have ht_eq : ((∏ w : InfinitePlace F, realEmb w ((c : F) * μ)) /
      (∏ w : InfinitePlace F, realEmb w ν)) ^ (1 / (g : ℝ)) =
      (c : ℝ) * ((∏ w : InfinitePlace F, realEmb w μ) /
      (∏ w : InfinitePlace F, realEmb w ν)) ^ (1 / (g : ℝ)) := by
    rw [hprod_c, mul_div_assoc, Real.mul_rpow (pow_nonneg hcR.le g) (div_nonneg hμ_pos.le hν_pos.le),
      ← Real.rpow_natCast (c : ℝ) g, ← Real.rpow_mul hcR.le, mul_one_div_cancel hg_pos.ne', Real.rpow_one]
  intro w; rw [ht_eq, map_mul, hreal_c, mul_div_assoc]
  exact ⟨by have := mul_le_mul_of_nonneg_left (h w).1 hcR.le; linarith,
         by have := mul_le_mul_of_nonneg_left (h w).2 hcR.le; linarith⟩

/-- Centered log-vector `L(x)(w) = log(σ_w(x)) - (1/g) ∑_{w'} log(σ_{w'}(x))`. -/
private def logRay (x : F) (w : InfinitePlace F) : ℝ :=
  Real.log (realEmb w x) -
    (∑ w' : InfinitePlace F, Real.log (realEmb w' x)) / (Fintype.card (InfinitePlace F) : ℝ)

private lemma logRay_sub_eq {μ ν : F} (hμ : NumberField.IsTotallyPositive μ)
    (hν : NumberField.IsTotallyPositive ν) (w : InfinitePlace F) :
    logRay μ w - logRay ν w =
      Real.log ((realEmb w μ / realEmb w ν) /
        ((∏ w' : InfinitePlace F, realEmb w' μ) /
          (∏ w' : InfinitePlace F, realEmb w' ν)) ^
            (1 / (Fintype.card (InfinitePlace F) : ℝ))) := by
  have hμw (w' : InfinitePlace F) : 0 < realEmb w' μ :=
    NumberField.isTotallyPositive_iff.mp hμ w' (IsTotallyReal.isReal w')
  have hνw (w' : InfinitePlace F) : 0 < realEmb w' ν :=
    NumberField.isTotallyPositive_iff.mp hν w' (IsTotallyReal.isReal w')
  have hPμ : 0 < ∏ w' : InfinitePlace F, realEmb w' μ := Finset.prod_pos fun w' _ ↦ hμw w'
  have hPν : 0 < ∏ w' : InfinitePlace F, realEmb w' ν := Finset.prod_pos fun w' _ ↦ hνw w'
  have ht_pos : 0 < ((∏ w' : InfinitePlace F, realEmb w' μ) /
      (∏ w' : InfinitePlace F, realEmb w' ν)) ^ (1 / (Fintype.card (InfinitePlace F) : ℝ)) :=
    Real.rpow_pos_of_pos (div_pos hPμ hPν) _
  rw [Real.log_div (div_pos (hμw w) (hνw w)).ne' ht_pos.ne',
    Real.log_div (hμw w).ne' (hνw w).ne', Real.log_rpow (div_pos hPμ hPν),
    Real.log_div hPμ.ne' hPν.ne', Real.log_prod fun w' _ ↦ (hμw w').ne',
    Real.log_prod fun w' _ ↦ (hνw w').ne']
  dsimp only [logRay]; ring

private lemma logRay_abs_le_of_mul_unit (U : Subgroup (𝓞 F)ˣ)
    (hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)) [U.FiniteIndex] :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ ν : F, NumberField.IsTotallyPositive ν →
      ∃ u : U, ∀ w : InfinitePlace F, |logRay ((((u.1 : 𝓞 F) : F)) * ν) w| ≤ R := by
  classical
  let e : ℕ := U.index
  have he_pos : 0 < e := Subgroup.index_pos
  have hpow_mem (u : (𝓞 F)ˣ) : u ^ e ∈ U := by
    have h1 : (QuotientGroup.mk u : (𝓞 F)ˣ ⧸ U) ^ e = 1 := by
      have : Finite ((𝓞 F)ˣ ⧸ U) := Subgroup.finite_quotient_of_finiteIndex
      let _ := Fintype.ofFinite ((𝓞 F)ˣ ⧸ U)
      rw [show e = Fintype.card ((𝓞 F)ˣ ⧸ U) by rw [← Nat.card_eq_fintype_card]; rfl]
      exact pow_card_eq_one
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h1; exact h1
  obtain ⟨C, hC0, hC⟩ :=
    GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.UnitLattice.multiples_relativelyDense F e he_pos
  let g : ℕ := Fintype.card (InfinitePlace F)
  have hg_pos : (0 : ℝ) < g := by
    dsimp only [g]; rw [card_infinitePlace_eq_finrank]
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  refine ⟨(g : ℝ) * C, mul_nonneg hg_pos.le hC0, fun ν hν ↦ ?_⟩
  have hνw (w : InfinitePlace F) : 0 < realEmb w ν :=
    NumberField.isTotallyPositive_iff.mp hν w (IsTotallyReal.isReal w)
  have hPν : 0 < ∏ w : InfinitePlace F, realEmb w ν := Finset.prod_pos fun w _ ↦ hνw w
  let t_ν : ℝ := (∏ w : InfinitePlace F, realEmb w ν) ^ (1 / (g : ℝ))
  have ht_ν_pos : 0 < t_ν := Real.rpow_pos_of_pos hPν _
  let y : NumberField.Units.dirichletUnitTheorem.logSpace F := fun w ↦ Real.log (realEmb w.1 ν / t_ν)
  obtain ⟨u₀, hu₀⟩ := hC y
  let u : U := ⟨u₀ ^ e, hpow_mem u₀⟩
  let s : F := (((u.1 : 𝓞 F) : F)) * ν
  have hu_tot : NumberField.IsTotallyPositive (((u.1 : 𝓞 F) : F)) :=
    NumberField.mem_totallyPositiveIntegerUnits.mp (hU u.2)
  have hs_tot : NumberField.IsTotallyPositive s := hu_tot.mul hν
  have hsw (w : InfinitePlace F) : 0 < realEmb w s :=
    NumberField.isTotallyPositive_iff.mp hs_tot w (IsTotallyReal.isReal w)
  have hPs : ∏ w : InfinitePlace F, realEmb w s = ∏ w : InfinitePlace F, realEmb w ν := by
    simp_rw [s, map_mul, Finset.prod_mul_distrib,
      prod_realEmb_totPosUnit_eq_one (hU u.2), one_mul]
  have hlogRay_eq (w : InfinitePlace F) : logRay s w = Real.log (realEmb w s / t_ν) := by
    rw [Real.log_div (hsw w).ne' ht_ν_pos.ne', Real.log_rpow hPν, ← hPs,
      Real.log_prod fun w' _ ↦ (hsw w').ne']
    dsimp only [logRay]; ring
  have hlog_ne (w : {w : InfinitePlace F // w ≠ NumberField.Units.dirichletUnitTheorem.w₀}) :
      |logRay s w.1| ≤ C := by
    rw [hlogRay_eq w.1]
    have hpos_u : 0 < realEmb w.1 ((u.1 : 𝓞 F) : F) :=
      NumberField.isTotallyPositive_iff.mp hu_tot w.1 (IsTotallyReal.isReal w.1)
    have hlog_u : NumberField.Units.logEmbedding F (Additive.ofMul u₀) w =
        Real.log (w.1 ((u₀ : 𝓞 F) : F)) := by
      simp [NumberField.Units.dirichletUnitTheorem.logEmbedding_component, IsTotallyReal.mult_eq]
    have habs_u : realEmb w.1 ((u.1 : 𝓞 F) : F) = (w.1 ((u₀ : 𝓞 F) : F)) ^ e := by
      rw [← abs_of_pos hpos_u, ← Real.norm_eq_abs,
        show realEmb w.1 ((u.1 : 𝓞 F) : F) = InfinitePlace.embedding_of_isReal
          (IsTotallyReal.isReal w.1) (((u₀ ^ e : (𝓞 F)ˣ) : 𝓞 F) : F) from rfl,
        InfinitePlace.norm_embedding_of_isReal, Units.val_pow_eq_pow_val]; push_cast; rw [map_pow]
    rw [show Real.log (realEmb w.1 s / t_ν) =
        y w + (e : ℝ) * NumberField.Units.logEmbedding F (Additive.ofMul u₀) w by
      dsimp only [s, y]
      rw [map_mul, mul_div_assoc, Real.log_mul hpos_u.ne' (div_pos (hνw w.1) ht_ν_pos).ne',
        habs_u, Real.log_pow, hlog_u, add_comm]]
    exact hu₀ w
  have hsum_zero : ∑ w : InfinitePlace F, logRay s w = 0 := by
    dsimp only [logRay]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_div_cancel₀ _ hg_pos.ne', sub_self]
  refine ⟨u, fun w ↦ ?_⟩
  let w₀ := NumberField.Units.dirichletUnitTheorem.w₀ (K := F)
  by_cases hw : w = w₀
  · subst hw
    have hsplit : logRay s w₀ = - ∑ w' ∈ Finset.univ.erase w₀, logRay s w' := by
      have := Finset.add_sum_erase Finset.univ (fun w' ↦ logRay s w') (Finset.mem_univ w₀); linarith
    rw [hsplit, abs_neg]
    calc |∑ w' ∈ Finset.univ.erase w₀, logRay s w'|
        ≤ ∑ w' ∈ Finset.univ.erase w₀, |logRay s w'| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ w' ∈ Finset.univ.erase w₀, C :=
          Finset.sum_le_sum fun w' hw' ↦ hlog_ne ⟨w', Finset.ne_of_mem_erase hw'⟩
      _ = ((Finset.univ.erase w₀).card : ℝ) * C := by simp
      _ ≤ (g : ℝ) * C := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ _) hC0
  · exact (hlog_ne ⟨w, hw⟩).trans (le_mul_of_one_le_left hC0 (by
      exact_mod_cast (show 1 ≤ g by
        rw [show g = Fintype.card (InfinitePlace F) from rfl, card_infinitePlace_eq_finrank]
        exact Module.finrank_pos)))

private lemma exists_coprime_approx_point (e : F) (he : NumberField.IsTotallyPositive e)
    (D : ℕ) (hD : D ≠ 0) (p : InfinitePlace F → ℝ) (η : ℝ) (hη : 0 < η) :
    ∃ a : 𝓞 F, NumberField.IsTotallyPositive (a : F) ∧
      Nat.Coprime (Algebra.norm ℤ a).natAbs D ∧
      ∀ w : InfinitePlace F,
        |logRay (e * (a : F) ^ 2) w -
          (p w - (∑ w' : InfinitePlace F, p w') / (Fintype.card (InfinitePlace F) : ℝ))| ≤ η := by
  let g : ℕ := Fintype.card (InfinitePlace F)
  have hg_pos : (0 : ℝ) < g := by
    dsimp only [g]; rw [card_infinitePlace_eq_finrank]
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hew (w : InfinitePlace F) : 0 < realEmb w e :=
    NumberField.isTotallyPositive_iff.mp he w (IsTotallyReal.isReal w)
  let t (w : InfinitePlace F) : ℝ := Real.exp (p w / 2) / Real.sqrt (realEmb w e)
  have ht_pos (w : InfinitePlace F) : 0 < t w := div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (hew w))
  let t_min : ℝ := Finset.univ.inf' Finset.univ_nonempty t
  have ht_min_pos : 0 < t_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun w _ ↦ ht_pos w
  let δ : ℝ := min (1 / 8) (η / 32)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le : δ ≤ 1 / 8 := min_le_left _ _
  obtain ⟨x, hx⟩ := Metric.denseRange_iff.mp
    (GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Density.denseRange_real_places F)
    t (δ * t_min) (mul_pos hδ_pos ht_min_pos)
  obtain ⟨m, b, hm_pos, hbm⟩ := exists_pos_nat_mul_mem_ringOfIntegers x
  have hDm_pos : (0 : ℝ) < (D : ℝ) * (m : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD)) (Nat.cast_pos.mpr hm_pos)
  let N_big : ℕ := Nat.ceil (1 / ((D : ℝ) * (m : ℝ) * (δ * t_min))) + 1
  have hN_pos : (0 : ℝ) < (N_big : ℝ) := by positivity
  let S : ℝ := (D : ℝ) * (N_big : ℝ) * (m : ℝ)
  have hS_pos : 0 < S := by positivity
  have hinv_lt : 1 / S < δ * t_min := by
    have hceil_lt : (Nat.ceil (1 / ((D : ℝ) * (m : ℝ) * (δ * t_min))) : ℝ) < (N_big : ℝ) :=
      Nat.cast_lt.mpr (Nat.lt_succ_self _)
    have hgt : 1 / ((D : ℝ) * (m : ℝ) * (δ * t_min)) < (N_big : ℝ) :=
      lt_of_le_of_lt (Nat.le_ceil _) hceil_lt
    rw [div_lt_iff₀ (by positivity)] at hgt; rw [div_lt_iff₀ hS_pos]; dsimp only [S]; nlinarith
  let a : 𝓞 F := 1 + (D : 𝓞 F) * ((N_big : 𝓞 F) * b)
  have ha_eq (w : InfinitePlace F) : realEmb w (a : F) / S = realEmb w x + 1 / S := by
    have haF : (a : F) = 1 + ((D : F) * (N_big : F) * (m : F)) * x := by
      simp only [a, map_add, map_one, map_mul, map_natCast, hbm]; ring
    rw [haF, map_add, map_one, map_mul, map_mul, map_mul, map_natCast, map_natCast, map_natCast]
    dsimp only [S]; field_simp [hS_pos.ne']; ring
  have happrox_a (w : InfinitePlace F) :
      (1 - 2 * δ) * t w < realEmb w (a : F) / S ∧ realEmb w (a : F) / S < (1 + 2 * δ) * t w := by
    have hxw : |realEmb w x - t w| < δ * t_min := by
      have h := (dist_pi_lt_iff (mul_pos hδ_pos ht_min_pos)).mp hx w
      rw [Real.dist_eq, abs_sub_comm] at h; exact h
    have hδt : δ * t_min ≤ δ * t w :=
      mul_le_mul_of_nonneg_left (Finset.inf'_le t (Finset.mem_univ w)) hδ_pos.le
    have h1S : 0 < 1 / S := div_pos one_pos hS_pos
    rw [ha_eq w]
    have h1 := (abs_lt.mp hxw).1; have h2 := (abs_lt.mp hxw).2
    constructor <;> linarith
  have ha_tot : NumberField.IsTotallyPositive (a : F) :=
    NumberField.isTotallyPositive_iff.mpr fun w _ ↦
      (div_pos_iff_of_pos_right hS_pos).mp (lt_trans (mul_pos (by linarith) (ht_pos w)) (happrox_a w).1)
  refine ⟨a, ha_tot, coprime_norm_one_add_mul D ((N_big : 𝓞 F) * b), fun w ↦ ?_⟩
  let v (w' : InfinitePlace F) : ℝ := Real.log (realEmb w' (e * (a : F) ^ 2) / S ^ 2)
  have hv_approx (w' : InfinitePlace F) : |v w' - p w'| ≤ η / 2 := by
    have hval : realEmb w' (e * (a : F) ^ 2) / S ^ 2 = realEmb w' e * (realEmb w' (a : F) / S) ^ 2 := by
      rw [map_mul, map_pow]; ring
    have ht_sq : realEmb w' e * (t w') ^ 2 = Real.exp (p w') := by
      dsimp only [t]
      rw [div_pow, Real.sq_sqrt (hew w').le, ← Real.exp_natCast_mul,
        show ((2 : ℕ) : ℝ) * (p w' / 2) = p w' by push_cast; ring, mul_div_cancel₀ _ (hew w').ne']
    have hlow : (1 - 2 * δ) ^ 2 * Real.exp (p w') < realEmb w' (e * (a : F) ^ 2) / S ^ 2 := by
      rw [hval, ← ht_sq, ← mul_assoc, mul_comm ((1 - 2 * δ) ^ 2), mul_assoc, ← mul_pow]
      exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (happrox_a w').1
        (mul_nonneg (by linarith) (ht_pos w').le) (by norm_num)) (hew w')
    have hhigh : realEmb w' (e * (a : F) ^ 2) / S ^ 2 < (1 + 2 * δ) ^ 2 * Real.exp (p w') := by
      rw [hval, ← ht_sq, ← mul_assoc, mul_comm ((1 + 2 * δ) ^ 2), mul_assoc, ← mul_pow]
      exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (happrox_a w').2
        (div_nonneg (NumberField.isTotallyPositive_iff.mp ha_tot w' (IsTotallyReal.isReal w')).le hS_pos.le)
        (by norm_num)) (hew w')
    have hδn : 32 * δ ≤ η := by linarith [min_le_right (1 / 8 : ℝ) (η / 32)]
    have hexp_lo : Real.exp (-(η / 2)) ≤ (1 - 2 * δ) ^ 2 :=
      (show Real.exp (-(η / 2)) ≤ 1 / (1 + η / 2) by
        rw [Real.exp_neg, one_div]; exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp (η / 2)])).trans
        (by rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg δ])
    have hexp_hi : (1 + 2 * δ) ^ 2 ≤ Real.exp (η / 2) :=
      (by nlinarith : (1 + 2 * δ) ^ 2 ≤ 1 + η / 2).trans (by linarith [Real.add_one_le_exp (η / 2)])
    have hlo' : Real.exp (p w' - η / 2) < realEmb w' (e * (a : F) ^ 2) / S ^ 2 := by
      rw [sub_eq_add_neg, Real.exp_add, mul_comm (Real.exp (p w'))]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hexp_lo (Real.exp_pos _).le) hlow
    have hhi' : realEmb w' (e * (a : F) ^ 2) / S ^ 2 < Real.exp (p w' + η / 2) := by
      rw [Real.exp_add, mul_comm (Real.exp (p w'))]
      exact lt_of_lt_of_le hhigh (mul_le_mul_of_nonneg_right hexp_hi (Real.exp_pos _).le)
    rw [abs_le]
    have h1 := Real.log_lt_log (Real.exp_pos _) hlo'
    have h2 := Real.log_lt_log (lt_trans (Real.exp_pos _) hlo') hhi'
    rw [Real.log_exp] at h1 h2; constructor <;> linarith
  have hlog_shift : logRay (e * (a : F) ^ 2) w = v w - (∑ w' : InfinitePlace F, v w') / (g : ℝ) := by
    have hpos_ea (w' : InfinitePlace F) : 0 < realEmb w' (e * (a : F) ^ 2) := by
      rw [map_mul, map_pow]
      exact mul_pos (hew w') (pow_pos
        (NumberField.isTotallyPositive_iff.mp ha_tot w' (IsTotallyReal.isReal w')) 2)
    have hv_eq (w' : InfinitePlace F) : v w' = Real.log (realEmb w' (e * (a : F) ^ 2)) - Real.log (S ^ 2) :=
      Real.log_div (hpos_ea w').ne' (pow_pos hS_pos 2).ne'
    simp_rw [hv_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp only [logRay, g]; field_simp [hg_pos.ne']; ring
  rw [hlog_shift, show (v w - (∑ w' : InfinitePlace F, v w') / (g : ℝ)) -
      (p w - (∑ w' : InfinitePlace F, p w') / (g : ℝ)) =
      (v w - p w) - (∑ w' : InfinitePlace F, (v w' - p w')) / (g : ℝ) by
    rw [Finset.sum_sub_distrib]; ring]
  have havg : |(∑ w' : InfinitePlace F, (v w' - p w')) / (g : ℝ)| ≤ η / 2 := by
    rw [abs_div, abs_of_pos hg_pos, div_le_iff₀ hg_pos]
    calc |∑ w' : InfinitePlace F, (v w' - p w')|
        ≤ ∑ w' : InfinitePlace F, |v w' - p w'| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : InfinitePlace F, (η / 2) := Finset.sum_le_sum fun w' _ ↦ hv_approx w'
      _ = (η / 2) * (g : ℝ) := by simp [g, mul_comm]
  exact (abs_sub _ _).trans (by linarith [hv_approx w])

/-- **Coprime Torus `ε`-Net (`M2a`):**
For any finite-index totally positive unit subgroup `U ≤ (𝓞 F)ˣ_+`, totally positive `e : F`,
nonzero `D : ℕ`, and `ε > 0`, there exist finitely many totally positive integers `a : Fin K → 𝓞 F`
with `Nat.Coprime (Algebra.norm ℤ (a j)).natAbs D` whose rays `[e · (a j)²]` form a multiplicative
`ε`-net in `ℝ_{>0}^g / (ℝ_{>0} · U)`. -/
theorem exists_torus_eps_net_coprime
    (U : Subgroup (𝓞 F)ˣ) (hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F))
    [U.FiniteIndex] (e : F) (he : NumberField.IsTotallyPositive e)
    (D : ℕ) (hD : D ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ (K : ℕ) (a : Fin K → 𝓞 F),
      (∀ j, NumberField.IsTotallyPositive ((a j : 𝓞 F) : F)) ∧
      (∀ j, Nat.Coprime (Algebra.norm ℤ (a j)).natAbs D) ∧
      ∀ (ν : F), NumberField.IsTotallyPositive ν →
        ∃ (j : Fin K) (u : U),
          RayApprox ε (e * ((a j : 𝓞 F) : F) ^ 2) ((((u.1 : 𝓞 F) : F)) * ν) := by
  classical
  let g : ℕ := Fintype.card (InfinitePlace F)
  have hg_pos : (0 : ℝ) < g := by
    dsimp only [g]; rw [card_infinitePlace_eq_finrank]
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  obtain ⟨R, _, hR⟩ := logRay_abs_le_of_mul_unit U hU
  let δ : ℝ := min (1 / 8) (ε / 8)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_half : 2 * δ ≤ 1 / 2 := by linarith [min_le_left (1 / 8 : ℝ) (ε / 8)]
  let Box : Set (InfinitePlace F → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-R) R
  have hBox_cpt : IsCompact Box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨S, -, hS_cov⟩ := hBox_cpt.elim_nhds_subcover (fun p ↦ Metric.ball p (δ / 2))
    (fun p _ ↦ Metric.ball_mem_nhds p (by positivity))
  let eFin := S.equivFin
  let pts : Fin S.card → (InfinitePlace F → ℝ) := fun j ↦ (eFin.symm j).1
  have hchoose (j : Fin S.card) := exists_coprime_approx_point e he D hD (pts j) (δ / 2) (by positivity)
  let a : Fin S.card → 𝓞 F := fun j ↦ (hchoose j).choose
  refine ⟨S.card, a, fun j ↦ (hchoose j).choose_spec.1, fun j ↦ (hchoose j).choose_spec.2.1,
    fun ν hν ↦ ?_⟩
  obtain ⟨u, hu⟩ := hR ν hν
  let ν' : F := (((u.1 : 𝓞 F) : F)) * ν
  have hν'_tot : NumberField.IsTotallyPositive ν' :=
    (NumberField.mem_totallyPositiveIntegerUnits.mp (hU u.2)).mul hν
  have hmem_U := hS_cov (show logRay ν' ∈ Box from fun w _ ↦ abs_le.mp (hu w))
  simp only [Set.mem_iUnion, exists_prop] at hmem_U
  obtain ⟨p, hpS, hp_ball⟩ := hmem_U
  let j : Fin S.card := eFin ⟨p, hpS⟩
  have hpts_j : pts j = p := by simp [pts, j]
  refine ⟨j, u, fun w ↦ ?_⟩
  have hmu_tot : NumberField.IsTotallyPositive (e * ((a j : 𝓞 F) : F) ^ 2) :=
    he.mul (by rw [sq]; exact ((hchoose j).choose_spec.1).mul (hchoose j).choose_spec.1)
  have ha_app : |logRay (e * ((a j : 𝓞 F) : F) ^ 2) w -
      (pts j w - (∑ w' : InfinitePlace F, pts j w') / (g : ℝ))| ≤ δ / 2 :=
    (hchoose j).choose_spec.2.2 w
  rw [hpts_j] at ha_app
  have hp_dist (w' : InfinitePlace F) : |logRay ν' w' - p w'| < δ / 2 := by
    have h := (dist_pi_lt_iff (by positivity : (0 : ℝ) < δ / 2)).mp hp_ball w'
    simpa [Real.dist_eq] using h
  have hsum_y : ∑ w' : InfinitePlace F, logRay ν' w' = 0 := by
    dsimp only [logRay]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_div_cancel₀ _ hg_pos.ne', sub_self]
  have havg_p : |(∑ w' : InfinitePlace F, p w') / (g : ℝ)| ≤ δ / 2 := by
    rw [abs_div, abs_of_pos hg_pos, div_le_iff₀ hg_pos,
      show ∑ w' : InfinitePlace F, p w' = ∑ w' : InfinitePlace F, (p w' - logRay ν' w') by
        rw [Finset.sum_sub_distrib, hsum_y, sub_zero]]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun w' _ ↦ show |p w' - logRay ν' w'| ≤ δ / 2 by
        rw [abs_sub_comm]; exact (hp_dist w').le).trans_eq (by simp [g, mul_comm]))
  have hdiff_log : |logRay (e * ((a j : 𝓞 F) : F) ^ 2) w - logRay ν' w| ≤ 2 * δ := by
    rw [show logRay (e * ((a j : 𝓞 F) : F) ^ 2) w - logRay ν' w =
        ((logRay (e * ((a j : 𝓞 F) : F) ^ 2) w - (p w - (∑ w' : InfinitePlace F, p w') / (g : ℝ))) +
          (p w - logRay ν' w)) - (∑ w' : InfinitePlace F, p w') / (g : ℝ) by ring]
    have h3 : |p w - logRay ν' w| ≤ δ / 2 := by rw [abs_sub_comm]; exact (hp_dist w).le
    have h4 := abs_add_le
      (logRay (e * ((a j : 𝓞 F) : F) ^ 2) w - (p w - (∑ w' : InfinitePlace F, p w') / (g : ℝ)))
      (p w - logRay ν' w)
    exact (abs_sub _ _).trans (by linarith)
  rw [logRay_sub_eq hmu_tot hν'_tot w] at hdiff_log
  let μ := e * ((a j : 𝓞 F) : F) ^ 2
  let t := ((∏ w' : InfinitePlace F, realEmb w' μ) /
            (∏ w' : InfinitePlace F, realEmb w' ν')) ^ (1 / (g : ℝ))
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (div_pos
    (Finset.prod_pos fun w' _ ↦ NumberField.isTotallyPositive_iff.mp hmu_tot w' (IsTotallyReal.isReal w'))
    (Finset.prod_pos fun w' _ ↦ NumberField.isTotallyPositive_iff.mp hν'_tot w' (IsTotallyReal.isReal w'))) _
  have hrat_pos : 0 < (realEmb w μ / realEmb w ν') / t :=
    div_pos (div_pos (NumberField.isTotallyPositive_iff.mp hmu_tot w (IsTotallyReal.isReal w))
      (NumberField.isTotallyPositive_iff.mp hν'_tot w (IsTotallyReal.isReal w))) ht_pos
  have hexp_bounds := abs_le.mp hdiff_log
  have hlo_exp : 1 - ε ≤ (realEmb w μ / realEmb w ν') / t := by
    have h1 : 1 - ε ≤ Real.exp (-(2 * δ)) := by
      have := min_le_right (1 / 8 : ℝ) (ε / 8); linarith [Real.add_one_le_exp (-(2 * δ))]
    have h2 := Real.exp_le_exp.mpr hexp_bounds.1; rw [Real.exp_log hrat_pos] at h2; exact h1.trans h2
  have hhi_exp : (realEmb w μ / realEmb w ν') / t ≤ 1 + ε := by
    have h1 := Real.exp_le_exp.mpr hexp_bounds.2; rw [Real.exp_log hrat_pos] at h1
    have h2 : Real.exp (2 * δ) ≤ 1 / (1 - 2 * δ) := by
      rw [one_div, show Real.exp (2 * δ) = (Real.exp (-(2 * δ)))⁻¹ by rw [Real.exp_neg, inv_inv]]
      exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp (-(2 * δ))])
    exact (h1.trans h2).trans (by rw [div_le_iff₀ (by linarith)]; have := min_le_right (1 / 8 : ℝ) (ε / 8); nlinarith)
  exact ⟨(le_div_iff₀ ht_pos).mp hlo_exp, (div_le_iff₀ ht_pos).mp hhi_exp⟩

end TorusEpsNet

end Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
