module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.GlobalMinCompactSectionHom
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.HigherLevelHint
public import Lib.HilbertModularForms.Geometry.Engine.RMAugMinCompactCuspChartProps
public import Lib.HilbertModularForms.Geometry.Engine.RMSmoothness
import Lib.Adelic.Adeles.Basic
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.LevelThetaUnitInvar
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.MinNormThetaPower
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.NormDivision
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.NormDivisionCover
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.NormDivisionInner
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.NormDomination
import Lib.HilbertModularForms.Geometry.Engine.FormalRingQ0LatSpecialFiber
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.MeanInequalities
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.CohenMacaulay.Ring
import TauCeti.RingTheory.KrullDimension.Regular
import TauCeti.RingTheory.KrullDimension.Secant

/-!
# Krull-Dimension Lower Bound `g + 1 ≤ ringKrullDim (RMLevelTorsionQ0LatRing ... O_unr)` (`M2b`)
-/
@[expose] public section
noncomputable section
open IsLocalRing NumberField NumberField.InfinitePlace Order TauCeti
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped nonZeroDivisors NumberField Classical
namespace Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
private lemma exists_pos_nat_mem_fracIdeal (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    ∃ d₀ : ℕ, 0 < d₀ ∧ (d₀ : F) ∈ (I : FractionalIdeal (𝓞 F)⁰ F) := by
  obtain ⟨z, hz, hz0⟩ : ∃ z ∈ (I : FractionalIdeal (𝓞 F)⁰ F), z ≠ 0 := by
    by_contra! h; exact Units.ne_zero I (FractionalIdeal.ext fun x ↦ ⟨fun hx ↦ by simp [h x hx], fun hx ↦ by rw [FractionalIdeal.mem_zero_iff] at hx; rw [hx]; exact (I : FractionalIdeal (𝓞 F)⁰ F).zero_mem⟩)
  obtain ⟨⟨a, s⟩, ha⟩ := IsLocalization.mk'_surjective (𝓞 F)⁰ z
  have ha0 : a ≠ 0 := fun h0 ↦ hz0 (by rw [← ha, h0]; simp)
  have ha_mem : (a : F) ∈ (I : FractionalIdeal (𝓞 F)⁰ F) := by
    have h1 := ((I : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem s.1 hz
    rwa [Algebra.smul_def, ← ha, IsLocalization.mk'_spec' F a s] at h1
  let J : Ideal (𝓞 F) := Ideal.span {a}; obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp (Ideal.absNorm_mem J)
  refine ⟨J.absNorm, Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp ha0)), ?_⟩
  have h2 := ((I : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem y ha_mem
  rwa [Algebra.smul_def, ← map_mul, mul_comm y a, ← hy, map_natCast] at h2

private lemma isNoetherianRing_rmLevelTorsionQ0Lat_field
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {i : ℕ} (k : Type) [Field k] :
    IsNoetherianRing (RMLevelTorsionQ0LatRing P he hn hr i k) := by
  let L := rmLevelTorsionQSubmodule P he hn hr i; let M₁ := rmLevelTorsionQLattice P he hn hr i; let U₁ := rmLevelTorsionUnitSubgroup P e n r i
  let hU₁ := rmLevelTorsionUnitSubgroup_le_totPos P e n r i
  have _ : U₁.FiniteIndex := rmLevelTorsionUnitSubgroup_finiteIndex P he hn hr i
  obtain ⟨d₀, hd₀_pos, hd₀_mem⟩ := exists_pos_nat_mem_fracIdeal M₁
  obtain ⟨ε, t₀, hε, hε_lt, ht₀, ht₀_half, hdom⟩ := exists_norm_domination_params U₁ hU₁ 2 one_lt_two
  obtain ⟨K, a, ha_pos, -, ha_net⟩ := exists_torus_eps_net_coprime U₁ hU₁ 1 isTotallyPositive_one 1 one_ne_zero ε hε
  have hμ_tot (j : Fin K) : NumberField.IsTotallyPositive ((d₀ : F) * ((a j : 𝓞 F) : F) ^ 2) :=
    (isTotallyPositive_iff.mpr fun _ _ ↦ by simpa using hd₀_pos).mul (by simpa [sq] using (ha_pos j).mul (ha_pos j))
  have hμ_mem (j : Fin K) : (d₀ : F) * ((a j : 𝓞 F) : F) ^ 2 ∈ L := by
    change _ ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F); rw [mul_comm, ← map_pow]; exact ((M₁ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem (a j ^ 2) hd₀_mem
  let μ (j : Fin K) : PosSupport M₁ := ⟨(d₀ : F) * ((a j : 𝓞 F) : F) ^ 2, hμ_mem j, Or.inr (hμ_tot j)⟩
  have hμ_ne (j : Fin K) : μ j ≠ PosSupport.zero M₁ := fun h0 ↦
    (isTotallyPositive_iff.mp (hμ_tot j) (Classical.arbitrary _) (IsTotallyReal.isReal _)).ne'
      (by have heq := congrArg (fun x : PosSupport M₁ ↦ realEmb (Classical.arbitrary _) x.1) h0; rwa [show (PosSupport.zero M₁).1 = (0 : F) from rfl, map_zero] at heq)
  refine isNoetherianRing_of_normDivisionSystem
    { y := fun j ↦ orbitSumLat k (μ j) (hμ_mem j), μ := μ, r_gap := 2, hr_gap := one_lt_two, hμ_ne := hμ_ne, hμ_L := hμ_mem
      hy_unit := fun j ↦ by rw [coeff_orbitSumLat, ite_eq_left ⟨1, Subtype.ext (by simp [PosSupport.smulUnit])⟩]; exact isUnit_one
      hy_support := fun j ν hνc ↦ Or.inl (by rw [coeff_orbitSumLat] at hνc; by_contra h; exact hνc (ite_eq_right h))
      ε := ε, t₀ := t₀, hε_pos := hε, hε_lt := hε_lt, ht₀_pos := ht₀, ht₀_half := ht₀_half, hdom := fun j ν hν ht ↦ hdom M₁ (μ j) (hμ_ne j) ν hν ht
      hcover := fun ν hν ↦ by
        obtain ⟨j, u, hj⟩ := ha_net ν.1 (ν.2.2.resolve_left fun h ↦ hν (Subtype.ext h))
        refine ⟨j, u, ?_⟩
        have hr_eq := rayApprox_pos_rat_mul (c := d₀) (by exact_mod_cast hd₀_pos) hj (by simpa [sq] using (ha_pos j).mul (ha_pos j))
          ((mem_totallyPositiveIntegerUnits.mp (hU₁ u.2)).mul (ν.2.2.resolve_left fun h ↦ hν (Subtype.ext h)))
        dsimp only [RayApprox, posNormReal] at hr_eq ⊢
        simpa only [one_div, μ, PosSupport.smulUnit, map_mul, map_natCast, one_mul, map_one, Rat.cast_natCast, map_ratCast] using hr_eq }

private lemma prod_rpow_eq_rpow_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    ∏ i ∈ s, f i ^ r = (∏ i ∈ s, f i) ^ r := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)), Real.mul_rpow (hf i (Finset.mem_insert_self i s)) (Finset.prod_nonneg fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))]

private lemma prod_le_prod_nn {ι : Type*} (s : Finset ι) {f g : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact mul_le_mul (hfg i (Finset.mem_insert_self _ _)) (ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)) (fun j hj ↦ hfg j (Finset.mem_insert_of_mem hj))) (Finset.prod_nonneg fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)) ((hf i (Finset.mem_insert_self _ _)).trans (hfg i (Finset.mem_insert_self _ _)))

private lemma posNormReal_rpow_add_le {M₁ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {a b : PosSupport M₁} (ha : a ≠ PosSupport.zero M₁) (hb : b ≠ PosSupport.zero M₁) :
    posNormReal a ^ (1 / (Fintype.card (InfinitePlace F) : ℝ)) + posNormReal b ^ (1 / (Fintype.card (InfinitePlace F) : ℝ)) ≤
      posNormReal (a.add b) ^ (1 / (Fintype.card (InfinitePlace F) : ℝ)) := by
  let g : ℕ := Fintype.card (InfinitePlace F)
  have hg_pos : (0 : ℝ) < g := by dsimp only [g]; rw [card_infinitePlace_eq_finrank]; exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have ha_pos (w : InfinitePlace F) : 0 < realEmb w a.1 := isTotallyPositive_iff.mp (a.2.2.resolve_left fun h ↦ ha (Subtype.ext h)) w (IsTotallyReal.isReal w)
  have hb_pos (w : InfinitePlace F) : 0 < realEmb w b.1 := isTotallyPositive_iff.mp (b.2.2.resolve_left fun h ↦ hb (Subtype.ext h)) w (IsTotallyReal.isReal w)
  have hs_pos (w : InfinitePlace F) : 0 < realEmb w (a.add b).1 := by change 0 < realEmb w (a.1 + b.1); rw [map_add]; exact add_pos (ha_pos w) (hb_pos w)
  have hwt_sum : ∑ _ : InfinitePlace F, (1 : ℝ) / g = 1 := by simp [g, hg_pos.ne']
  have hga := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ ↦ (1 : ℝ) / g) (fun w ↦ realEmb w a.1 / realEmb w (a.add b).1) (fun _ _ ↦ by positivity) hwt_sum (fun w _ ↦ div_nonneg (ha_pos w).le (hs_pos w).le)
  have hgb := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ ↦ (1 : ℝ) / g) (fun w ↦ realEmb w b.1 / realEmb w (a.add b).1) (fun _ _ ↦ by positivity) hwt_sum (fun w _ ↦ div_nonneg (hb_pos w).le (hs_pos w).le)
  have hS_pos : 0 < posNormReal (a.add b) := Finset.prod_pos fun w _ ↦ hs_pos w
  rw [prod_rpow_eq_rpow_prod _ _ (fun w _ ↦ div_nonneg (ha_pos w).le (hs_pos w).le), Finset.prod_div_distrib] at hga
  rw [prod_rpow_eq_rpow_prod _ _ (fun w _ ↦ div_nonneg (hb_pos w).le (hs_pos w).le), Finset.prod_div_distrib] at hgb
  change (posNormReal a / posNormReal (a.add b)) ^ (1 / (g : ℝ)) ≤ _ at hga
  change (posNormReal b / posNormReal (a.add b)) ^ (1 / (g : ℝ)) ≤ _ at hgb
  rw [Real.div_rpow (posNormReal_nonneg a) hS_pos.le] at hga; rw [Real.div_rpow (posNormReal_nonneg b) hS_pos.le] at hgb
  have hsum_ab : ∑ w : InfinitePlace F, (1 : ℝ) / g * (realEmb w a.1 / realEmb w (a.add b).1) + ∑ w : InfinitePlace F, (1 : ℝ) / g * (realEmb w b.1 / realEmb w (a.add b).1) = 1 := by
    rw [← Finset.sum_add_distrib]; simp_rw [← mul_add, ← add_div]
    have h1 (w : InfinitePlace F) : (realEmb w a.1 + realEmb w b.1) / realEmb w (a.add b).1 = 1 := by rw [← map_add (realEmb w)]; exact div_self (hs_pos w).ne'
    simpa [h1, mul_one] using hwt_sum
  have hle := add_le_add hga hgb; rwa [hsum_ab, ← add_div, div_le_one (Real.rpow_pos_of_pos hS_pos _)] at hle

private lemma finrank_quot_ideal_pow_le {R k : Type*} [CommRing R] [Field k] [Algebra k R]
    {J : Ideal R} {b₀ d : ℕ} (B₀ : Fin b₀ → R) (hB₀ : Submodule.span k (Set.range fun j ↦ (J.restrictScalars k).mkQ (B₀ j)) = ⊤)
    (qs : Fin d → R) (hJ : J = Ideal.span (Set.range qs)) (m : ℕ) :
    Module.Finite k (R ⧸ (J ^ m).restrictScalars k) ∧ Module.finrank k (R ⧸ (J ^ m).restrictScalars k) ≤ b₀ * m ^ d := by
  let mon (e : Fin d → ℕ) : R := ∏ j : Fin d, qs j ^ e j
  have hmon_mem (e : Fin d → ℕ) : mon e ∈ J ^ ∑ j, e j := by
    change (∏ j ∈ Finset.univ, qs j ^ e j) ∈ J ^ ∑ j ∈ Finset.univ, e j
    induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, pow_add]; exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hJ ▸ Ideal.subset_span ⟨j, rfl⟩) _) ih
  have hI_pow (n : ℕ) : J ^ n ≤ Ideal.span {x : R | ∃ e : Fin d → ℕ, ∑ j, e j = n ∧ x = mon e} := by
    induction n with
    | zero => rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]; exact Ideal.subset_span ⟨fun _ ↦ 0, by simp, by simp [mon]⟩
    | succ n ihn =>
      rw [pow_succ, Ideal.mul_le]
      suffices h_all : ∀ b ∈ Ideal.span (Set.range qs), ∀ a ∈ J ^ n, a * b ∈ Ideal.span {x : R | ∃ e, ∑ j, e j = n + 1 ∧ x = mon e} from fun a ha b hb ↦ h_all b (hJ ▸ hb) a ha
      refine fun b hb ↦ Submodule.span_induction (fun b ⟨j, hj⟩ a ha ↦ ?_) (fun _ _ ↦ by rw [mul_zero]; exact Ideal.zero_mem _)
        (fun x y _ _ h1 h2 a ha ↦ by rw [mul_add]; exact Ideal.add_mem _ (h1 a ha) (h2 a ha))
        (fun r x _ h a ha ↦ by rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ r (h a ha)) hb
      subst hj
      refine Submodule.span_induction (fun a ⟨e, he_sum, he_eq⟩ ↦ ?_) (by rw [zero_mul]; exact Ideal.zero_mem _)
        (fun _ _ _ _ h1 h2 ↦ by rw [add_mul]; exact Ideal.add_mem _ h1 h2)
        (fun r _ _ h ↦ by rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ r h) (ihn ha)
      subst he_eq; refine Ideal.subset_span ⟨Function.update e j (e j + 1), ?_, ?_⟩
      · have hs := Finset.add_sum_erase Finset.univ e (Finset.mem_univ j)
        have hs' := Finset.add_sum_erase Finset.univ (Function.update e j (e j + 1)) (Finset.mem_univ j)
        rw [← hs] at he_sum; rw [← hs', Function.update_self, Finset.sum_congr rfl fun x hx ↦ Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _]; omega
      · simp only [mon]
        rw [← Finset.mul_prod_erase Finset.univ (fun x ↦ qs x ^ e x) (Finset.mem_univ j)]; symm
        rw [← Finset.mul_prod_erase Finset.univ (fun t ↦ qs t ^ Function.update e j (e j + 1) t) (Finset.mem_univ j), Function.update_self,
          Finset.prod_congr rfl fun x hx ↦ congrArg (qs x ^ ·) (Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _), pow_succ']; ring
  let πJ := (J.restrictScalars k).mkQ; let πm := ((J ^ m).restrictScalars k).mkQ
  let gen (p : Fin b₀ × (Fin d → Fin m)) : R ⧸ (J ^ m).restrictScalars k := πm (B₀ p.1 * ∏ j, qs j ^ (p.2 j).1)
  have hspan_n (n : ℕ) (hnm : n ≤ m) (x : R) : ∃ comb : R, πm comb ∈ Submodule.span k (Set.range gen) ∧ x - comb ∈ J ^ n := by
    induction n with
    | zero => exact ⟨0, Submodule.zero_mem _, by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top⟩
    | succ n ihn =>
      obtain ⟨comb, hcomb, hz⟩ := ihn (Nat.le_of_succ_le hnm); obtain ⟨c_m, hcm_sup, hcm_eq⟩ := Submodule.mem_span_set.mp (hI_pow n hz)
      have hterm (u : c_m.support) : ∃ c_u : R, πm c_u ∈ Submodule.span k (Set.range gen) ∧ c_m u.1 • u.1 - c_u ∈ J ^ (n + 1) := by
        obtain ⟨e, he_sum, he_eq⟩ := hcm_sup u.2
        have he_lt (j : Fin d) : e j < m := lt_of_le_of_lt ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans he_sum.le) hnm
        have hmem_I : πJ (c_m u.1) ∈ Submodule.span k (Set.range fun j ↦ πJ (B₀ j)) := hB₀ ▸ trivial
        rw [Submodule.mem_span_range_iff_exists_fun k] at hmem_I; obtain ⟨α, hα⟩ := hmem_I
        have hdiff : c_m u.1 - ∑ j, algebraMap k R (α j) * B₀ j ∈ J := (Submodule.Quotient.mk_eq_zero _).mp <| by
          change πJ (c_m u.1 - ∑ j, algebraMap k R (α j) * B₀ j) = 0; rw [map_sub, map_sum]; simp_rw [← Algebra.smul_def, map_smul, hα, sub_self]
        refine ⟨∑ j, α j • (B₀ j * mon e), ?_, ?_⟩
        · rw [map_sum]; refine Submodule.sum_mem _ fun j _ ↦ ?_
          rw [map_smul]; exact Submodule.smul_mem _ _ (show πm (B₀ j * mon e) ∈ Submodule.span k (Set.range gen) from Submodule.subset_span ⟨(j, fun t ↦ ⟨e t, he_lt t⟩), rfl⟩)
        · rw [show c_m u.1 • u.1 - ∑ j, α j • (B₀ j * mon e) = (c_m u.1 - ∑ j, algebraMap k R (α j) * B₀ j) * mon e by
            rw [he_eq]; simp_rw [Algebra.smul_def, ← mul_assoc, ← Finset.sum_mul, sub_mul]; rfl]
          rw [pow_succ']; exact Ideal.mul_mem_mul hdiff (he_sum ▸ hmon_mem e)
      choose cu hcu_span hcu_mem using hterm; refine ⟨comb + ∑ u : c_m.support, cu u, ?_, ?_⟩
      · rw [map_add, map_sum]; exact Submodule.add_mem _ hcomb (Submodule.sum_mem _ fun u _ ↦ hcu_span u)
      · rw [Finsupp.sum] at hcm_eq
        rw [show x - (comb + ∑ u : c_m.support, cu u) = ∑ u : c_m.support, (c_m u.1 • u.1 - cu u) by
          rw [Finset.sum_sub_distrib, Finset.sum_coe_sort (s := c_m.support) (fun a ↦ c_m a • a), hcm_eq]; ring]
        exact Ideal.sum_mem _ fun u _ ↦ hcu_mem u
  have hsp_top : Submodule.span k (Set.range gen) = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x; obtain ⟨comb, hcomb, hdiff⟩ := hspan_n m le_rfl x
    exact ((Submodule.Quotient.mk_eq_zero _).mpr hdiff |> sub_eq_zero.mp : Submodule.Quotient.mk x = πm comb) ▸ hcomb
  let φ_gen : (Fin b₀ × (Fin d → Fin m) → k) →ₗ[k] (R ⧸ (J ^ m).restrictScalars k) :=
    (Finsupp.linearCombination k gen).comp (Finsupp.linearEquivFunOnFinite k k _).symm.toLinearMap
  have hsurj : Function.Surjective φ_gen := fun y ↦ by
    obtain ⟨c, hc⟩ := (LinearMap.mem_range (f := Finsupp.linearCombination k gen)).mp
      (by rw [Finsupp.range_linearCombination]; exact (eq_top_iff.mp hsp_top (Submodule.mem_top : y ∈ ⊤)))
    exact ⟨Finsupp.linearEquivFunOnFinite k k _ c, by simpa [φ_gen] using hc⟩
  exact ⟨Module.Finite.of_surjective φ_gen hsurj,
    (LinearMap.finrank_le_finrank_of_surjective hsurj).trans_eq (by rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin])⟩

private lemma pow_maximalIdeal_posNormReal_le {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {i : ℕ} (k : Type) [Field k]
    [IsLocalRing (RMLevelTorsionQ0LatRing P he hn hr i k)] (cc : RMLevelTorsionQ0LatRing P he hn hr i k →+* k)
    (hcc_def : ∀ f, cc f = f.1.1.coeff (PosSupport.zero _)) (hmax_eq : maximalIdeal (RMLevelTorsionQ0LatRing P he hn hr i k) = RingHom.ker cc)
    (M : ℕ) (f : RMLevelTorsionQ0LatRing P he hn hr i k) (hf : f ∈ maximalIdeal _ ^ M)
    (ν : PosSupport (rmLevelTorsionQLattice P he hn hr i)) (hν : f.1.1.coeff ν ≠ 0) :
    (M : ℝ) ≤ (posNormScale (rmLevelTorsionQLattice P he hn hr i) * posNormReal ν) ^ (1 / (Fintype.card (InfinitePlace F) : ℝ)) := by
  let M₁ := rmLevelTorsionQLattice P he hn hr i; let gR := Fintype.card (InfinitePlace F)
  induction M generalizing f ν with
  | zero => simpa using Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) (posNormReal_nonneg ν)) _
  | succ M ih =>
    rw [pow_succ] at hf
    suffices H : ∀ (x : RMLevelTorsionQ0LatRing P he hn hr i k), x ∈ maximalIdeal _ ^ M * maximalIdeal _ →
        ∀ ν : PosSupport M₁, x.1.1.coeff ν ≠ 0 → ((M + 1 : ℕ) : ℝ) ≤ (posNormScale M₁ * posNormReal ν) ^ (1 / (gR : ℝ)) from H f hf ν hν
    intro x hx; refine Submodule.mul_induction_on hx (fun a ha b hb ν hν ↦ ?_) (fun u v hu hv ν hν ↦ ?_)
    · change ∑ p ∈ posPairs M₁ ν, a.1.1.coeff p.1 * b.1.1.coeff p.2 ≠ 0 at hν
      obtain ⟨⟨ν₁, ν₂⟩, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hν; have hν₁ := left_ne_zero_of_mul hne; have hν₂ := right_ne_zero_of_mul hne
      have hne₂ : ν₂ ≠ PosSupport.zero M₁ := fun h0 ↦ hν₂ (by rw [h0, ← hcc_def]; exact (hmax_eq ▸ hb :))
      have hsc_pos : (0 : ℝ) < posNormScale M₁ := Nat.cast_pos.mpr (posNormScale_pos M₁)
      have h1_le : (1 : ℝ) ≤ (posNormScale M₁ * posNormReal ν₂) ^ (1 / (gR : ℝ)) := by
        have h1 := mul_pos hsc_pos (posNormReal_pos hne₂); rw [posNormReal_eq_div_scale, mul_div_cancel₀ _ hsc_pos.ne'] at h1 ⊢
        exact Real.one_le_rpow (by exact_mod_cast (by exact_mod_cast h1 : 0 < posNormInt M₁ ν₂)) (by positivity)
      have hp_add : ν₁.add ν₂ = ν := Subtype.ext (FormalQSeries.mem_posPairs.mp hp)
      by_cases hM0 : M = 0
      · subst hM0; simp only [zero_add, Nat.cast_one]
        have hle_real : posNormReal ν₂ ≤ posNormReal ν := prod_le_prod_nn Finset.univ
          (fun w _ ↦ (isTotallyPositive_iff.mp (ν₂.2.2.resolve_left fun h ↦ hne₂ (Subtype.ext h)) w (IsTotallyReal.isReal w)).le)
          fun w _ ↦ by
            have hnn1 : 0 ≤ realEmb w ν₁.1 := by rcases ν₁.2.2 with h0 | hp1 <;> [simp [h0]; exact (isTotallyPositive_iff.mp hp1 w (IsTotallyReal.isReal w)).le]
            rw [← hp_add]; change realEmb w ν₂.1 ≤ realEmb w (ν₁.1 + ν₂.1); rw [map_add]; linarith
        exact h1_le.trans (Real.rpow_le_rpow (mul_nonneg hsc_pos.le (posNormReal_pos hne₂).le) (mul_le_mul_of_nonneg_left hle_real hsc_pos.le) (by positivity))
      · have hne₁ : ν₁ ≠ PosSupport.zero M₁ := fun h0 ↦ hν₁ (by have ha1 : a ∈ maximalIdeal _ := Ideal.pow_le_self hM0 ha; rw [h0, ← hcc_def]; exact (hmax_eq ▸ ha1 :))
        have hne_ν : ν ≠ PosSupport.zero M₁ := fun h0 ↦ (add_pos (isTotallyPositive_iff.mp (ν₁.2.2.resolve_left fun h ↦ hne₁ (Subtype.ext h)) (Classical.arbitrary _) (IsTotallyReal.isReal _))
          (isTotallyPositive_iff.mp (ν₂.2.2.resolve_left fun h ↦ hne₂ (Subtype.ext h)) (Classical.arbitrary _) (IsTotallyReal.isReal _))).ne'
          (by have hv := congrArg (fun x : PosSupport M₁ ↦ realEmb (Classical.arbitrary _) x.1) (hp_add.trans h0); rwa [show (PosSupport.zero M₁).1 = (0 : F) from rfl, map_zero, show (ν₁.add ν₂).1 = ν₁.1 + ν₂.1 from rfl, map_add] at hv)
        rw [Nat.cast_add, Nat.cast_one]
        calc (M + 1 : ℝ) ≤ (posNormScale M₁ * posNormReal ν₁) ^ (1 / (gR : ℝ)) + (posNormScale M₁ * posNormReal ν₂) ^ (1 / (gR : ℝ)) := by linarith [ih a ha ν₁ hν₁]
          _ = (posNormScale M₁) ^ (1 / (gR : ℝ)) * (posNormReal ν₁ ^ (1 / (gR : ℝ)) + posNormReal ν₂ ^ (1 / (gR : ℝ))) := by rw [Real.mul_rpow (Nat.cast_nonneg _) (posNormReal_pos hne₁).le, Real.mul_rpow (Nat.cast_nonneg _) (posNormReal_pos hne₂).le, ← mul_add]
          _ ≤ (posNormScale M₁) ^ (1 / (gR : ℝ)) * posNormReal ν ^ (1 / (gR : ℝ)) := mul_le_mul_of_nonneg_left (hp_add ▸ posNormReal_rpow_add_le hne₁ hne₂) (by positivity)
          _ = (posNormScale M₁ * posNormReal ν) ^ (1 / (gR : ℝ)) := (Real.mul_rpow (Nat.cast_nonneg _) (posNormReal_pos hne_ν).le).symm
    · by_cases hu0 : u.1.1.coeff ν = 0
      · exact hv ν (by change u.1.1.coeff ν + v.1.1.coeff ν ≠ 0 at hν; rwa [hu0, zero_add] at hν)
      · exact hu ν hu0

theorem finrank_add_one_le_ringKrullDim_rmLevelTorsionQ0Lat
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {i : ℕ} {O_unr : Type} [CommRing O_unr] [IsDomain O_unr] [IsDiscreteValuationRing O_unr] :
    (Module.finrank ℚ F : WithBot ℕ∞) + 1 ≤ ringKrullDim (RMLevelTorsionQ0LatRing P he hn hr i O_unr) := by
  let L := rmLevelTorsionQSubmodule P he hn hr i; let M₁ := rmLevelTorsionQLattice P he hn hr i; let U₁ := rmLevelTorsionUnitSubgroup P e n r i
  let hU₁ := rmLevelTorsionUnitSubgroup_le_totPos P e n r i
  have _ : U₁.FiniteIndex := rmLevelTorsionUnitSubgroup_finiteIndex P he hn hr i
  let T_unr := RMLevelTorsionQ0LatRing P he hn hr i O_unr; let k := ResidueField O_unr; let T_k := RMLevelTorsionQ0LatRing P he hn hr i k
  obtain ⟨ϖ, hϖ_irr⟩ := IsDiscreteValuationRing.exists_irreducible O_unr
  let eqv_quot : T_unr ⧸ Ideal.span {FormalRingQ0Lat.constHom O_unr ϖ} ≃+* T_k := formalRingQ0Lat_quot_equiv (L := L) (M_hi := M₁)
    (hL_hi := le_rfl) (U := U₁) (hU := hU₁) (hUL := fun u _ ν hν ↦ ((M₁ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem (u : 𝓞 F) hν)
    (IsLocalRing.residue O_unr) IsLocalRing.residue_surjective (by rw [IsLocalRing.ker_residue, (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ_irr])
  have _ : IsDomain T_unr := isDomain_formalRingQ0Lat
  have hmin : ∀ p ∈ minimalPrimes T_unr, FormalRingQ0Lat.constHom O_unr ϖ ∉ p := fun p hp hmem ↦ by
    have hp0 : p = ⊥ := le_antisymm (hp.2 ⟨Ideal.isPrime_bot, bot_le⟩ bot_le) bot_le
    exact hϖ_irr.ne_zero (by simpa using (show (if PosSupport.zero M₁ = PosSupport.zero M₁ then ϖ else 0) = 0 from congrArg (fun f : T_unr ↦ f.1.1.coeff (PosSupport.zero M₁)) (Ideal.mem_bot.mp (hp0 ▸ hmem))))
  suffices hTk : (Module.finrank ℚ F : WithBot ℕ∞) ≤ ringKrullDim T_k from
    (by gcongr : (Module.finrank ℚ F : WithBot ℕ∞) + 1 ≤ ringKrullDim T_k + 1).trans ((TauCeti.ringKrullDim_quotient_span_singleton_succ_le_of_notMem_minimalPrimes hmin).trans' (by rw [ringKrullDim_eq_of_ringEquiv eqv_quot]))
  have _ : IsNoetherianRing T_k := isNoetherianRing_rmLevelTorsionQ0Lat_field k; have _ : IsLocalRing T_k := isLocalRing_formalRingQ0Lat
  let cc : T_k →+* k := { toFun := fun f ↦ f.1.1.coeff (PosSupport.zero M₁), map_one' := FormalQSeries.constCoeffHom.map_one, map_zero' := FormalQSeries.constCoeffHom.map_zero, map_add' := fun _ _ ↦ FormalQSeries.constCoeffHom.map_add _ _, map_mul' := fun _ _ ↦ FormalQSeries.constCoeffHom.map_mul _ _ }
  have hcc_const (c : k) : cc (FormalRingQ0Lat.constHom k c) = c := by change (if PosSupport.zero M₁ = PosSupport.zero M₁ then c else 0) = c; simp
  have hmax_eq : maximalIdeal T_k = RingHom.ker cc := (IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective cc fun c ↦ ⟨FormalRingQ0Lat.constHom k c, hcc_const c⟩)).symm
  let _ : Algebra k T_k := (FormalRingQ0Lat.constHom k).toAlgebra
  obtain ⟨qs, hqs, hdim0⟩ := TauCeti.exists_isSecant_supportDim_eq_zero (R := T_k) (M := T_k); let d := qs.length; let I : Ideal T_k := Ideal.ofList qs
  have hI_le : I ≤ maximalIdeal T_k := Ideal.span_le.mpr fun x hx ↦ hqs.mem_maximalIdeal x (by simpa [Ideal.ofList] using hx)
  have hd_le : (d : WithBot ℕ∞) ≤ ringKrullDim T_k := by have h1 := hqs.supportDim_add_length_eq; rw [hdim0, zero_add] at h1; exact h1 ▸ Module.supportDim_le_ringKrullDim T_k T_k
  have hrad : I.radical = maximalIdeal T_k := le_antisymm ((maximalIdeal.isMaximal T_k).isPrime.radical_le_iff.mpr hI_le) <|
    Ideal.radical_eq_sInf I ▸ le_sInf fun P ⟨hIP, hP⟩ ↦ by
      have hsup (Q : Ideal T_k) [hQ : Q.IsPrime] (hIQ : I ≤ Q) :
          (⟨Q, hQ⟩ : PrimeSpectrum T_k) ∈ Module.support T_k (TauCeti.prefixQuotient T_k qs) :=
        (Module.mem_support_iff_of_finite).2 fun r hr ↦ by
          rw [Module.mem_annihilator] at hr
          have hmk1 : r • (Submodule.Quotient.mk (1 : T_k) : TauCeti.prefixQuotient T_k qs) = 0 := hr _
          rw [← Submodule.Quotient.mk_smul] at hmk1; simp only [smul_eq_mul, mul_one] at hmk1
          exact hIQ (Submodule.smul_le.mpr (fun _ ha _ _ ↦ I.mul_mem_right _ ha) ((Submodule.Quotient.mk_eq_zero (I • ⊤ : Submodule T_k T_k)).mp hmk1))
      rcases lt_or_eq_of_le (IsLocalRing.le_maximalIdeal hP.ne_top) with hlt | heq
      · exfalso; have h1 : (1 : WithBot ℕ∞) ≤ Module.supportDim T_k (TauCeti.prefixQuotient T_k qs) :=
          Order.one_le_krullDim_iff.mpr ⟨⟨⟨P, hP⟩, hsup P hIP⟩, ⟨⟨maximalIdeal T_k, (maximalIdeal.isMaximal T_k).isPrime⟩, hsup (maximalIdeal T_k) hI_le⟩, hlt⟩
        rw [hdim0] at h1; norm_num at h1
      · exact heq.symm.le
  obtain ⟨r₀, hr₀⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (by rw [hrad] : maximalIdeal T_k ≤ I.radical) (IsNoetherian.noetherian _)
  obtain ⟨S_m, hS_m⟩ := IsNoetherian.noetherian (maximalIdeal T_k); let e_m := (Fintype.equivFinOfCardEq (Fintype.card_coe S_m)).symm
  have hgm : Submodule.span T_k (Set.range fun j : Fin S_m.card ↦ (e_m j).1) = maximalIdeal T_k := by
    rw [← hS_m]; congr 1; ext x; exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (e_m j).2, fun hx ↦ ⟨e_m.symm ⟨x, hx⟩, by simp⟩⟩
  have hmax_top : Submodule.span k (Set.range fun (_ : Fin 1) ↦ ((maximalIdeal T_k).restrictScalars k).mkQ (1 : T_k)) = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have hdiff : ((maximalIdeal T_k).restrictScalars k).mkQ (x - FormalRingQ0Lat.constHom k (cc x)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (by rw [Submodule.restrictScalars_mem, hmax_eq, RingHom.mem_ker, map_sub, hcc_const, sub_self])
    rw [map_sub, sub_eq_zero] at hdiff; change ((maximalIdeal T_k).restrictScalars k).mkQ x ∈ _; rw [hdiff, ← mul_one (FormalRingQ0Lat.constHom k (cc x))]
    change ((maximalIdeal T_k).restrictScalars k).mkQ (cc x • (1 : T_k)) ∈ _; rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  have _ := (finrank_quot_ideal_pow_le (fun _ ↦ 1) hmax_top (fun j ↦ (e_m j).1) hgm.symm (max r₀ 1)).1
  have _ : Module.Finite k (T_k ⧸ I.restrictScalars k) := Module.Finite.of_surjective
    (Submodule.liftQ ((maximalIdeal T_k ^ max r₀ 1).restrictScalars k) (I.restrictScalars k).mkQ fun a ha ↦ (Submodule.Quotient.mk_eq_zero _).mpr (hr₀ (Ideal.pow_le_pow_right (le_max_left _ _) ha)))
    fun x ↦ by obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x; exact ⟨Submodule.Quotient.mk a, rfl⟩
  obtain ⟨S_B, hS_B⟩ := Module.Finite.fg_top (R := k) (M := T_k ⧸ I.restrictScalars k)
  let e_B := (Fintype.equivFinOfCardEq (Fintype.card_coe S_B)).symm; let b₀ := S_B.card; let B₀ (j : Fin b₀) : T_k := (e_B j).1.out
  have hB₀ : Submodule.span k (Set.range fun j ↦ (I.restrictScalars k).mkQ (B₀ j)) = ⊤ :=
    eq_top_iff.mpr (hS_B ▸ Submodule.span_le.mpr fun x hx ↦ Submodule.subset_span ⟨e_B.symm ⟨x, hx⟩, by
      change Submodule.Quotient.mk ((e_B (e_B.symm ⟨x, hx⟩)).1.out) = x; rw [Equiv.apply_symm_apply]; exact Quotient.out_eq x⟩)
  have hfin_pow_le (m : ℕ) : Module.Finite k (T_k ⧸ (maximalIdeal T_k ^ m).restrictScalars k) ∧ Module.finrank k (T_k ⧸ (maximalIdeal T_k ^ m).restrictScalars k) ≤ b₀ * m ^ d := by
    have h1 := finrank_quot_ideal_pow_le B₀ hB₀ (fun j : Fin d ↦ qs[j]) (by simp only [I, Ideal.ofList]; congr 1; ext x; exact ⟨fun h ↦ let ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h; ⟨⟨i, hi⟩, he⟩, fun ⟨y, he⟩ ↦ List.mem_iff_getElem.mpr ⟨y.1, y.2, he⟩⟩) m; have _ := h1.1
    let mkQm := Submodule.liftQ ((I ^ m).restrictScalars k) ((maximalIdeal T_k ^ m).restrictScalars k).mkQ fun a ha ↦ (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.pow_right_mono hI_le m ha)
    have hsurj : Function.Surjective mkQm := fun x ↦ by obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x; exact ⟨Submodule.Quotient.mk a, rfl⟩
    exact ⟨Module.Finite.of_surjective mkQm hsurj, (LinearMap.finrank_le_finrank_of_surjective hsurj).trans h1.2⟩
  let g : ℕ := Module.finrank ℚ F; let gR : ℕ := Fintype.card (InfinitePlace F); have hg_eq : gR = g := card_infinitePlace_eq_finrank; have _ : Nonempty (Fin g) := ⟨⟨0, Module.finrank_pos⟩⟩
  obtain ⟨d₁, hd₁_pos, hd₁_mem⟩ := exists_pos_nat_mem_fracIdeal M₁; let b_rat := Module.finBasis ℚ F
  choose m_rat b_int hm_mem using fun j : Fin g ↦ exists_pos_nat_mul_mem_ringOfIntegers (b_rat j); let v (j : Fin g) : F := (d₁ : F) * ((m_rat j : F) * b_rat j)
  have hv_mem (j : Fin g) : v j ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) := by
    dsimp only [v]; rw [mul_comm, ← (hm_mem j).2]; exact ((M₁ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem (b_int j) hd₁_mem
  have hv_indep : LinearIndependent ℚ v :=
    (show (fun j ↦ Units.mk0 ((d₁ : ℚ) * m_rat j) (mul_ne_zero (Nat.cast_ne_zero.mpr hd₁_pos.ne') (Nat.cast_ne_zero.mpr (hm_mem j).1.ne')) • b_rat j) = v from
      funext fun j ↦ by simp [v, Units.smul_def, Rat.smul_def, mul_assoc]) ▸ b_rat.linearIndependent.units_smul _
  have hv_top : Submodule.span ℚ (Set.range v) = ⊤ := hv_indep.span_eq_top_of_card_eq_finrank (by simp [g])
  obtain ⟨c_d, hc_d⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp (hv_top ▸ trivial : (d₁ : F) ∈ Submodule.span ℚ (Set.range v))
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, c_d j₀ ≠ 0 := by by_contra! h0; exact (Nat.cast_ne_zero.mpr hd₁_pos.ne' : (d₁ : F) ≠ 0) (by simpa [h0] using hc_d.symm)
  let B_neg : ℝ := Finset.univ.sup' Finset.univ_nonempty fun p : Fin g × InfinitePlace F ↦ |realEmb p.2 (v p.1)| / realEmb p.2 (d₁ : F)
  let K_sh : ℕ := Nat.ceil B_neg + 1; let w (j : Fin g) : F := if j = j₀ then (d₁ : F) else v j + (K_sh : F) * (d₁ : F)
  have hw_mem (j : Fin g) : w j ∈ L := by
    change w j ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F); by_cases hj : j = j₀
    · simp [w, hj, hd₁_mem]
    · simp only [w, hj, ↓reduceIte]; exact Submodule.add_mem _ (hv_mem j) (by simpa [Algebra.smul_def] using ((M₁ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem (K_sh : 𝓞 F) hd₁_mem)
  have hw_tot (j : Fin g) : NumberField.IsTotallyPositive (w j) := isTotallyPositive_iff.mpr fun w' _ ↦ by
    change 0 < realEmb w' (w j); by_cases hj : j = j₀; · simp [w, hj, hd₁_pos]
    · simp only [w, hj, ↓reduceIte, map_add, map_mul, map_natCast]
      have h1 : |realEmb w' (v j)| < (K_sh : ℝ) * (d₁ : ℝ) := by
        simpa only [map_natCast] using (div_lt_iff₀ (by simpa using hd₁_pos)).mp
          ((Finset.le_sup' (f := fun p : Fin g × InfinitePlace F ↦ |realEmb p.2 (v p.1)| / realEmb p.2 (d₁ : F)) (Finset.mem_univ (j, w'))).trans_lt
            (lt_of_le_of_lt (Nat.le_ceil B_neg) (by exact_mod_cast Nat.lt_succ_self (Nat.ceil B_neg))))
      linarith [neg_le_abs (realEmb w' (v j))]
  have hw_indep : LinearIndependent ℚ w := by
    refine linearIndependent_of_top_le_span_of_card_eq_finrank (fun x _ ↦ ?_) (by simp [g])
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp (hv_top ▸ trivial : x ∈ Submodule.span ℚ (Set.range v))
    have hd_w : (d₁ : F) ∈ Submodule.span ℚ (Set.range w) := Submodule.subset_span ⟨j₀, by simp [w]⟩
    have hv_ne (j' : Fin g) (hj' : j' ≠ j₀) : v j' ∈ Submodule.span ℚ (Set.range w) :=
      (show v j' = w j' - (K_sh : ℚ) • (d₁ : F) by simp [w, hj', Algebra.smul_def]) ▸ Submodule.sub_mem _ (Submodule.subset_span ⟨j', rfl⟩) (Submodule.smul_mem _ _ hd_w)
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
    rcases eq_or_ne j j₀ with rfl | hj; · rw [show v j = (c_d j)⁻¹ • ((d₁ : F) - ∑ t ∈ Finset.univ.erase j, c_d t • v t) by rw [← hc_d, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hj₀, one_smul]]; exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hd_w (Submodule.sum_mem _ fun t ht ↦ Submodule.smul_mem _ _ (hv_ne t (Finset.ne_of_mem_erase ht))))
    · exact hv_ne j hj
  let U_bd := {u : U₁ // ∀ w' : InfinitePlace F, realEmb w' ((u.1 : 𝓞 F) : F) ≤ 2}
  have _ : Finite U_bd := by
    have h_fin := finite_posSupport_trace_le_lat M₁ (2 * gR * d₁ : ℝ)
    exact @Finite.of_injective _ _ h_fin (fun u : U_bd ↦ (⟨⟨((u.1.1 : 𝓞 F) : F) * (d₁ : F),
      (by simpa [Algebra.smul_def] using ((M₁ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem (u.1.1 : 𝓞 F) hd₁_mem),
      Or.inr ((mem_totallyPositiveIntegerUnits.mp (hU₁ u.1.2)).mul (isTotallyPositive_iff.mpr fun _ _ ↦ by simpa using hd₁_pos))⟩,
      by simp_rw [map_mul, map_natCast]; exact (Finset.sum_le_sum fun w' _ ↦ mul_le_mul_of_nonneg_right (u.2 w') (Nat.cast_nonneg _)).trans_eq (by simp [gR]; ring)⟩ :
      {ν : PosSupport M₁ // ∑ w' : InfinitePlace F, realEmb w' ν.1 ≤ (2 * gR * d₁ : ℝ)}))
      fun ⟨⟨u₁, _⟩, _⟩ ⟨⟨u₂, _⟩, _⟩ h ↦ Subtype.ext (Subtype.ext (Units.ext (FaithfulSMul.algebraMap_injective (𝓞 F) F
        (mul_right_cancel₀ (Nat.cast_ne_zero.mpr hd₁_pos.ne') (congrArg (fun x : {ν : PosSupport M₁ // _} ↦ x.1.1) h)))))
  let N₀ : ℕ := Nat.card U_bd; let C_box : ℝ := ∏ w' : InfinitePlace F, ∑ j : Fin g, realEmb w' (w j)
  let C₂ : ℕ := Nat.ceil ((posNormScale M₁ * C_box) ^ (1 / (gR : ℝ)))
  suffices hgd : g ≤ d from (Nat.cast_le.mpr hgd : (g : WithBot ℕ∞) ≤ d).trans hd_le
  by_contra hlt; have hdg : d + 1 ≤ g := Nat.lt_of_not_ge hlt
  let K₀ : ℕ := N₀ * b₀ * (2 * C₂ + 2) ^ d + 2; have hK₀_pos : 0 < K₀ := by positivity
  let νOf (c : Fin g → Fin K₀) : PosSupport M₁ := ⟨∑ j : Fin g, ((K₀ + (c j).1 + 1 : ℕ) : F) * w j,
    Submodule.sum_mem _ fun j _ ↦ by simpa [Algebra.smul_def] using ((M₁ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem ((K₀ + (c j).1 + 1 : ℕ) : 𝓞 F) (hw_mem j),
    Or.inr (isTotallyPositive_iff.mpr fun w' _ ↦ by change 0 < (realEmb w') _; rw [map_sum]; exact Finset.sum_pos (fun j _ ↦ by rw [map_mul, map_natCast]; exact mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) (isTotallyPositive_iff.mp (hw_tot j) w' (IsTotallyReal.isReal w'))) ⟨⟨0, Module.finrank_pos⟩, Finset.mem_univ _⟩)⟩
  have hνOf_inj : Function.Injective νOf := fun c₁ c₂ h ↦ funext fun j ↦ by
    have heq : ∑ t, (((K₀ + (c₁ t).1 + 1 : ℕ) : ℚ) - ((K₀ + (c₂ t).1 + 1 : ℕ) : ℚ)) • w t = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, Rat.smul_def, Rat.cast_natCast]; exact sub_eq_zero.mpr (congrArg Subtype.val h)
    have hc := Fintype.linearIndependent_iff.mp hw_indep _ heq j; rw [sub_eq_zero, Nat.cast_inj] at hc; exact Fin.ext (by omega)
  let S_box : Setoid (Fin g → Fin K₀) :=
    { r c₁ c₂ := ∃ u : U₁, PosSupport.smulUnit u.1 (hU₁ u.2) (νOf c₁) = νOf c₂
      iseqv := ⟨fun c ↦ ⟨1, Subtype.ext (by simp [PosSupport.smulUnit])⟩,
        fun ⟨u, hu⟩ ↦ ⟨u⁻¹, Subtype.ext (by rw [← hu]; change algebraMap (𝓞 F) F ((u⁻¹ : U₁) : (𝓞 F)ˣ) * (algebraMap (𝓞 F) F (u.1 : (𝓞 F)ˣ) * (νOf _).1) = _; rw [← mul_assoc, ← map_mul, ← Units.val_mul, Subgroup.coe_inv, inv_mul_cancel, Units.val_one, map_one, one_mul])⟩,
        fun ⟨u₁, h₁⟩ ⟨u₂, h₂⟩ ↦ ⟨u₂ * u₁, Subtype.ext (by rw [← h₂, ← h₁]; change ((((u₂ * u₁ : U₁) : (𝓞 F)ˣ) : F) * _) = _; simp [PosSupport.smulUnit, mul_assoc])⟩⟩ }
  let Q_box := Quotient S_box; have _ : Fintype Q_box := Quotient.fintype S_box; have _ : Fintype U_bd := Fintype.ofFinite U_bd
  have hν_emb (c : Fin g → Fin K₀) (w' : InfinitePlace F) : (K₀ : ℝ) * ∑ j : Fin g, realEmb w' (w j) ≤ realEmb w' (νOf c).1 ∧ realEmb w' (νOf c).1 ≤ (2 * K₀ : ℝ) * ∑ j : Fin g, realEmb w' (w j) := by
    have hval : realEmb w' (νOf c).1 = ∑ j : Fin g, ((K₀ + (c j).1 + 1 : ℕ) : ℝ) * realEmb w' (w j) := by simp [νOf, map_sum, map_mul, map_natCast]
    have hw_nn (j : Fin g) : 0 ≤ realEmb w' (w j) := (isTotallyPositive_iff.mp (hw_tot j) w' (IsTotallyReal.isReal w')).le
    rw [hval, Finset.mul_sum, Finset.mul_sum]; exact ⟨Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right _ _ |>.trans (Nat.le_succ _)) (hw_nn j),
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (by exact_mod_cast show K₀ + (c j).1 + 1 ≤ 2 * K₀ by have := (c j).2; omega) (hw_nn j)⟩
  have hcard_box : K₀ ^ g ≤ N₀ * Fintype.card Q_box := by
    have hfib (q : Q_box) : Fintype.card {c : Fin g → Fin K₀ // Quotient.mk S_box c = q} ≤ N₀ := by
      choose u hu using fun c : {c // Quotient.mk S_box c = q} ↦ (Quotient.exact ((Quotient.out_eq q).trans c.2.symm) : S_box.r q.out c.1)
      let φ : {c // Quotient.mk S_box c = q} → U_bd := fun c ↦ ⟨u c, fun w' ↦ by
        have hs_pos : 0 < ∑ j : Fin g, realEmb w' (w j) := Finset.sum_pos (fun j _ ↦ isTotallyPositive_iff.mp (hw_tot j) w' (IsTotallyReal.isReal w')) ⟨⟨0, Module.finrank_pos⟩, Finset.mem_univ _⟩
        have hq_pos : 0 < realEmb w' (νOf q.out).1 := lt_of_lt_of_le (mul_pos (by exact_mod_cast hK₀_pos) hs_pos) (hν_emb q.out w').1
        have heq : realEmb w' ((u c).1 : F) * realEmb w' (νOf q.out).1 = realEmb w' (νOf c.1).1 := by rw [← map_mul]; exact congrArg (fun x : PosSupport M₁ ↦ realEmb w' x.1) (hu c)
        exact le_of_mul_le_mul_right (heq.symm ▸ (hν_emb c.1 w').2.trans ((by ring : (2 * K₀ : ℝ) * _ = 2 * (K₀ * _)).trans_le (mul_le_mul_of_nonneg_left (hν_emb q.out w').1 zero_le_two))) hq_pos⟩
      exact (Fintype.card_le_of_injective φ fun c₁ c₂ h ↦ Subtype.ext (hνOf_inj <| by have : u c₁ = u c₂ := Subtype.ext_iff.mp h; rw [← hu c₁, ← hu c₂, this])).trans_eq (Nat.card_eq_fintype_card (α := U_bd)).symm
    exact (calc K₀ ^ g = Fintype.card (Fin g → Fin K₀) := by simp [Fintype.card_fin]
      _ = ∑ q : Q_box, Fintype.card {c // Quotient.mk S_box c = q} := by rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk S_box))]
      _ ≤ ∑ _ : Q_box, N₀ := Finset.sum_le_sum fun q _ ↦ hfib q
      _ = N₀ * Fintype.card Q_box := by simp [mul_comm])
  let M_pow : ℕ := (2 * C₂ + 2) * K₀; have _ := (hfin_pow_le M_pow).1
  let basisQ (q : Q_box) : T_k := orbitSumLat k (νOf q.out) (νOf q.out).2.1
  have hQ_indep : LinearIndependent k (fun q : Q_box ↦ ((maximalIdeal T_k ^ M_pow).restrictScalars k).mkQ (basisQ q)) := by
    rw [Fintype.linearIndependent_iff]; intro a ha q; by_contra hq0
    have hf_mem : (∑ q' : Q_box, FormalRingQ0Lat.constHom k (a q') * basisQ q') ∈ maximalIdeal T_k ^ M_pow := by
      rw [← Submodule.restrictScalars_mem k, ← Submodule.Quotient.mk_eq_zero]
      change ((maximalIdeal T_k ^ M_pow).restrictScalars k).mkQ (∑ q', FormalRingQ0Lat.constHom k (a q') * basisQ q') = 0
      rw [map_sum]; exact (Finset.sum_congr rfl fun x _ ↦ (map_smul (((maximalIdeal T_k ^ M_pow).restrictScalars k).mkQ) (a x) (basisQ x)).symm).trans ha
    have hcm (c : k) (f : T_k) (ν : PosSupport M₁) : (FormalRingQ0Lat.constHom k c * f).1.1.coeff ν = c * f.1.1.coeff ν := by
      change ∑ p ∈ posPairs M₁ ν, (if p.1 = PosSupport.zero M₁ then c else 0) * f.1.1.coeff p.2 = c * f.1.1.coeff ν
      rw [Finset.sum_eq_single (PosSupport.zero M₁, ν)]
      · simp
      · intro p hp hne; have h1 : p.1 ≠ PosSupport.zero M₁ := fun h ↦ hne <| Prod.ext h <| Subtype.ext <| by
          have hp_eq := FormalQSeries.mem_posPairs.mp hp; rw [h] at hp_eq; simpa [PosSupport.zero] using (hp_eq : (PosSupport.zero M₁ : F) + p.2 = ν)
        simp [h1]
      · exact fun h ↦ absurd (FormalQSeries.mem_posPairs.mpr (by simp [PosSupport.zero])) h
    have hcoeff : (∑ q' : Q_box, FormalRingQ0Lat.constHom k (a q') * basisQ q').1.1.coeff (νOf q.out) = a q := by
      rw [coeff_finset_sum, Finset.sum_eq_single q]
      · rw [hcm, show (basisQ q).1.1.coeff (νOf q.out) = 1 from (coeff_orbitSumLat (L := L) (M_hi := M₁) (hL_hi := le_rfl) (U := U₁) (hU := hU₁) (hUL := rmLevelTorsionQSubmodule_smul P he hn hr i) (O := k) (νOf q.out) (νOf q.out).2.1 (νOf q.out)).trans (ite_eq_left_iff.mpr fun h ↦ absurd ⟨1, Subtype.ext (by simp [PosSupport.smulUnit])⟩ h), mul_one]
      · intro q' _ hne; rw [hcm, show (basisQ q').1.1.coeff (νOf q.out) = 0 from (coeff_orbitSumLat (L := L) (M_hi := M₁) (hL_hi := le_rfl) (U := U₁) (hU := hU₁) (hUL := rmLevelTorsionQSubmodule_smul P he hn hr i) (O := k) (νOf q'.out) (νOf q'.out).2.1 (νOf q.out)).trans (ite_eq_right_iff.mpr fun ⟨u, hu⟩ ↦ absurd (Quotient.out_eq q' ▸ Quotient.out_eq q ▸ Quotient.sound ⟨u, hu⟩) hne), mul_zero]
      · simp
    have hnorm_le : posNormReal (νOf q.out) ≤ (2 * K₀ : ℝ) ^ gR * C_box :=
      (prod_le_prod_nn Finset.univ (fun w' _ ↦ mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun j _ ↦ (isTotallyPositive_iff.mp (hw_tot j) w' (IsTotallyReal.isReal w')).le) |>.trans (hν_emb q.out w').1) fun w' _ ↦ (hν_emb q.out w').2).trans_eq (by simp [C_box, gR, Finset.prod_mul_distrib])
    have hgR_pos : (0 : ℝ) < gR := by rw [hg_eq]; exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
    have h1 : (posNormScale M₁ * posNormReal (νOf q.out)) ^ (1 / (gR : ℝ)) ≤ (2 * K₀ : ℝ) * (posNormScale M₁ * C_box) ^ (1 / (gR : ℝ)) := by
      have hC_nn : 0 ≤ C_box := Finset.prod_nonneg fun w' _ ↦ Finset.sum_nonneg fun j _ ↦ (isTotallyPositive_iff.mp (hw_tot j) w' (IsTotallyReal.isReal w')).le
      have h1a : ((2 * K₀ : ℝ) ^ gR * (posNormScale M₁ * C_box)) ^ (1 / (gR : ℝ)) = (2 * K₀ : ℝ) * (posNormScale M₁ * C_box) ^ (1 / (gR : ℝ)) := by rw [← Real.rpow_natCast, Real.mul_rpow (by positivity) (mul_nonneg (Nat.cast_nonneg _) hC_nn), ← Real.rpow_mul (by positivity), mul_one_div_cancel hgR_pos.ne', Real.rpow_one]
      exact (Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg _) (posNormReal_nonneg _)) ((mul_le_mul_of_nonneg_left hnorm_le (Nat.cast_nonneg _)).trans_eq (by ring)) (by positivity)).trans_eq h1a
    have h4 : (2 * C₂ + 2) * K₀ ≤ 2 * C₂ * K₀ := (by exact_mod_cast (pow_maximalIdeal_posNormReal_le k cc (fun _ ↦ rfl) hmax_eq M_pow _ hf_mem (νOf q.out) (hcoeff ▸ hq0)).trans (h1.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity))) : M_pow ≤ 2 * K₀ * C₂).trans_eq (by ring)
    rw [add_mul] at h4; exact absurd h4 (not_le_of_gt (lt_add_of_pos_right _ (mul_pos Nat.zero_lt_two hK₀_pos)))
  have hfin_lt : (N₀ * b₀ * (2 * C₂ + 2) ^ d) * K₀ ^ d < K₀ ^ g := (Nat.mul_lt_mul_of_pos_right (by dsimp only [K₀]; omega) (pow_pos hK₀_pos d)).trans_le ((pow_succ' K₀ d).symm ▸ Nat.pow_le_pow_right hK₀_pos hdg)
  exact ((hcard_box.trans (Nat.mul_le_mul_left N₀ (hQ_indep.fintype_card_le_finrank.trans (hfin_pow_le M_pow).2))).trans_eq (by simp only [M_pow, mul_pow]; ring) |>.trans_lt hfin_lt).false.elim
end Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
