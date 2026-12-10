module

public import Lib.HilbertModularForms.Analytic.HalfSpace
import Lib.Adelic.Adeles.Basic
import Lib.HilbertModularForms.FiniteDim.Bound
import Lib.HilbertModularForms.FiniteDim.SiegelGeometry
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.Tactic.Lemma
import TauCeti.NumberTheory.NumberField.Units.Dirichlet
import TauCeti.RingTheory.Henselian.Basic

/-!
# Unit-Orbit Exponential Bounds for Hilbert Poincaré Series (`PoincareBounds`)

1. `summable_inv_trace_totPosUnits`: summability of `(∑_w τ_w(u))⁻¹` over totally positive units.
2. `tsum_norm_eF_orbit_le`: `∑_{u ∈ U} ‖eF (u * ν) z‖ ≤ C_U(ν) * (∏_w Im z_w)^{-1/g}`.
-/

@[expose] public section

noncomputable section

open Complex Filter IsDedekindDomain NumberField UpperHalfPlane
open Lib.HilbertModularForms
open scoped Matrix nonZeroDivisors NumberField Topology UpperHalfPlane Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity

section PoincareBounds

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Product summability on `Fin r → ℤ` for a nonnegative summable function. -/
private lemma summable_pi_fin_prod {f : ℤ → ℝ} (hf_nn : ∀ m, 0 ≤ f m) (hf : Summable f) :
    ∀ r : ℕ, Summable fun e : Fin r → ℤ ↦ ∏ i : Fin r, f (e i)
  | 0 => (hasSum_fintype _).summable
  | r + 1 => by
    have ih := summable_pi_fin_prod hf_nn hf r
    have hprod : Summable fun p : ℤ × (Fin r → ℤ) ↦ f p.1 * ∏ i : Fin r, f (p.2 i) :=
      hf.mul_of_nonneg ih hf_nn (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ hf_nn _)
    let e : (Fin (r + 1) → ℤ) ≃ ℤ × (Fin r → ℤ) :=
      { toFun := fun v ↦ (v 0, fun i ↦ v i.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun v ↦ by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun p ↦ by ext <;> rfl }
    refine (hprod.comp_injective e.injective).congr fun v ↦ ?_
    exact (Fin.prod_univ_succ fun i : Fin (r + 1) ↦ f (v i)).symm

/-- Summability of `1 / Tr(u)` over all totally positive units of `𝓞 F` via Dirichlet's unit
theorem (exponential growth in the unit log-lattice). -/
theorem summable_inv_trace_totPosUnits :
    Summable fun u : NumberField.totallyPositiveIntegerUnits (K := F) ↦
      (∑ w : InfinitePlace F, realEmb w ((u.1 : 𝓞 F) : F))⁻¹ := by
  classical
  let r := NumberField.Units.rank F
  let g := Fintype.card (InfinitePlace F)
  let logSpace := NumberField.Units.dirichletUnitTheorem.logSpace F
  let w₀ := NumberField.Units.dirichletUnitTheorem.w₀ (K := F)
  let b := NumberField.Units.basisUnitLattice F
  have hcard : Fintype.card {w : InfinitePlace F // w ≠ w₀} + 1 = g := by
    have h1 : Fintype.card {w : InfinitePlace F // w ≠ w₀} = (Finset.univ.erase w₀).card := by
      rw [Fintype.card_subtype]; congr 1; ext w; simp [Finset.mem_erase]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ w₀)]
    exact Nat.sub_add_cancel Fintype.card_pos
  let L : (Fin r → ℝ) →ₗ[ℝ] logSpace :=
    { toFun := fun x ↦ ∑ i : Fin r, x i • (b i : logSpace)
      map_add' := fun x y ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by simp [Finset.smul_sum, smul_smul] }
  have hL_surj : Function.Surjective L := by
    rw [← LinearMap.range_eq_top, eq_top_iff,
      ← NumberField.Units.dirichletUnitTheorem.unitLattice_span_eq_top F, Submodule.span_le]
    intro v hv
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp (b.mem_span ⟨v, hv⟩)
    refine ⟨fun i ↦ (c i : ℝ), ?_⟩
    ext w
    change (∑ i : Fin r, (c i : ℝ) • (b i : logSpace)) w = v w
    rw [Finset.sum_apply]
    simp_rw [Pi.smul_apply, smul_eq_mul]
    simpa [Finset.sum_apply, zsmul_eq_mul] using congrFun (congrArg Subtype.val hc) w
  have hfin_eq : Module.finrank ℝ (Fin r → ℝ) = Module.finrank ℝ logSpace := by
    rw [Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card]
    have hrank := NumberField.Units.rank_add_one F
    rw [Nat.card_eq_fintype_card] at hrank
    change r = Fintype.card {w : InfinitePlace F // w ≠ w₀}
    omega
  have hL_bij : Function.Bijective L :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mpr hL_surj, hL_surj⟩
  let eL : (Fin r → ℝ) ≃L[ℝ] logSpace :=
    (LinearEquiv.ofBijective L hL_bij).toContinuousLinearEquiv
  let eLinv : logSpace →L[ℝ] (Fin r → ℝ) := eL.symm.toContinuousLinearMap
  let Cinv : ℝ := ‖eLinv‖ + 1
  have hCinv_pos : 0 < Cinv := by positivity
  let α : ℝ := (Cinv * (g : ℝ) * ((r : ℝ) + 1))⁻¹
  have hα_pos : 0 < α := by
    have hg_pos : (0 : ℝ) < g := Nat.cast_pos.mpr Fintype.card_pos
    positivity
  let ρ : ℝ := Real.exp (-α)
  have hρ_nn : 0 ≤ ρ := (Real.exp_pos _).le
  have hρ_lt : ρ < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα_pos)
  have hgeomZ : Summable fun m : ℤ ↦ ρ ^ m.natAbs := by
    have hnat : Summable fun n : ℕ ↦ ρ ^ n := summable_geometric_of_lt_one hρ_nn hρ_lt
    exact (summable_int_iff_summable_nat_and_neg).mpr ⟨hnat, by simpa using hnat⟩
  have hgeom_pi : Summable fun e : Fin r → ℤ ↦ ∏ i : Fin r, ρ ^ (e i).natAbs :=
    summable_pi_fin_prod (fun _ ↦ pow_nonneg hρ_nn _) hgeomZ r
  let φ : NumberField.totallyPositiveIntegerUnits (K := F) →
      NumberField.Units.torsion F × (Fin r → ℤ) :=
    fun u ↦ let p := NumberField.unitsMulEquivTorsionProdMultiplicative F u.1
      (p.1, Multiplicative.toAdd p.2)
  have hφ_inj : Function.Injective φ := fun u₁ u₂ h ↦ by
    apply Subtype.ext
    apply (NumberField.unitsMulEquivTorsionProdMultiplicative F).injective
    exact Prod.ext (congrArg Prod.fst h) (Multiplicative.toAdd.injective (congrArg Prod.snd h))
  let _ : Fintype (NumberField.Units.torsion F) := Fintype.ofFinite _
  have hdom_sum : Summable fun p : NumberField.Units.torsion F × (Fin r → ℤ) ↦
      ∏ i : Fin r, ρ ^ (p.2 i).natAbs :=
    ((hasSum_fintype fun _ : NumberField.Units.torsion F ↦ (1 : ℝ)).summable.mul_of_nonneg
      hgeom_pi (fun _ ↦ zero_le_one) (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ pow_nonneg hρ_nn _)).congr
      fun p ↦ by simp
  refine Summable.of_nonneg_of_le (fun u ↦ inv_nonneg.mpr (Finset.sum_nonneg fun w _ ↦
      (NumberField.isTotallyPositive_iff.mp (NumberField.mem_totallyPositiveIntegerUnits.mp u.2)
        w (IsTotallyReal.isReal w)).le))
    (fun u ↦ ?_) (hdom_sum.comp_injective hφ_inj)
  let e : Fin r → ℤ := (φ u).2
  have hu_eq : u.1 = ((φ u).1 : (𝓞 F)ˣ) * ∏ i : Fin r, NumberField.Units.fundSystem F i ^ e i := by
    have h1 := (NumberField.unitsMulEquivTorsionProdMultiplicative F).symm_apply_apply u.1
    rw [NumberField.unitsMulEquivTorsionProdMultiplicative_symm_apply] at h1
    exact h1.symm
  have hnorm_u (w : InfinitePlace F) :
      w ((u.1 : 𝓞 F) : F) = realEmb w ((u.1 : 𝓞 F) : F) := by
    have hw_pos : 0 < realEmb w ((u.1 : 𝓞 F) : F) :=
      NumberField.isTotallyPositive_iff.mp (NumberField.mem_totallyPositiveIntegerUnits.mp u.2)
        w (IsTotallyReal.isReal w)
    rw [← InfinitePlace.norm_embedding_of_isReal (IsTotallyReal.isReal w), Real.norm_eq_abs]
    exact abs_of_pos hw_pos
  have hlog_eq (w : InfinitePlace F) :
      Real.log (realEmb w ((u.1 : 𝓞 F) : F)) =
        ∑ i : Fin r, (e i : ℝ) * Real.log (w ((NumberField.Units.fundSystem F i : 𝓞 F) : F)) := by
    rw [← hnorm_u w, hu_eq]
    have hcoe_mul : (((((φ u).1 : (𝓞 F)ˣ) *
          ∏ i : Fin r, NumberField.Units.fundSystem F i ^ e i : (𝓞 F)ˣ) : 𝓞 F) : F) =
        ((((φ u).1 : (𝓞 F)ˣ) : 𝓞 F) : F) *
          (((∏ i : Fin r, NumberField.Units.fundSystem F i ^ e i : (𝓞 F)ˣ) : 𝓞 F) : F) := by
      simp [Units.val_mul]
    have hprod_ne : w (((∏ i : Fin r, NumberField.Units.fundSystem F i ^ e i : (𝓞 F)ˣ) : 𝓞 F) : F) ≠ 0 := by
      rw [map_ne_zero]
      exact fun h ↦ Units.ne_zero _ (FaithfulSMul.algebraMap_injective (𝓞 F) F (h.trans (map_zero _).symm))
    rw [hcoe_mul, map_mul, Real.log_mul (by simp) hprod_ne]
    have hζ1 : w ((((φ u).1 : (𝓞 F)ˣ) : 𝓞 F) : F) = 1 := by
      obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp
        (isOfFinOrder_of_finite ((φ u).1 : NumberField.Units.torsion F))
      have h1 : (w ((((φ u).1 : (𝓞 F)ˣ) : 𝓞 F) : F)) ^ n = 1 := by
        rw [← map_pow, ← map_pow, ← Units.val_pow_eq_pow_val,
          show ((φ u).1 : (𝓞 F)ˣ) ^ n = 1 from congrArg Subtype.val hpow,
          Units.val_one, map_one, map_one]
      exact (pow_eq_one_iff_of_nonneg (AbsoluteValue.nonneg _ _) hn.ne').mp h1
    rw [hζ1, Real.log_one, zero_add]
    have hprod : w (((∏ i : Fin r, NumberField.Units.fundSystem F i ^ e i : (𝓞 F)ˣ) : 𝓞 F) : F) =
        ∏ i : Fin r, (w ((NumberField.Units.fundSystem F i : 𝓞 F) : F)) ^ e i := by
      have hcoe : (((∏ i : Fin r, NumberField.Units.fundSystem F i ^ e i : (𝓞 F)ˣ) : 𝓞 F) : F) =
          ∏ i : Fin r, (((NumberField.Units.fundSystem F i : 𝓞 F) : F) ^ e i) := by
        let ghom : (𝓞 F)ˣ →* Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom
        change ((Units.coeHom F) (ghom (∏ i : Fin r, NumberField.Units.fundSystem F i ^ e i))) = _
        rw [map_prod, map_prod]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [map_zpow, Units.coeHom_apply, Units.val_zpow_eq_zpow_val]; rfl
      rw [hcoe, map_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← InfinitePlace.norm_embedding_of_isReal (IsTotallyReal.isReal w),
        ← InfinitePlace.norm_embedding_of_isReal (IsTotallyReal.isReal w),
        map_zpow₀, norm_zpow]
    rw [hprod, Real.log_prod fun i _ ↦ zpow_ne_zero _ (by simp)]
    exact Finset.sum_congr rfl fun i _ ↦ Real.log_zpow _ _
  have hlog_sum : ∑ w : InfinitePlace F, Real.log (realEmb w ((u.1 : 𝓞 F) : F)) = 0 := by
    have hsum := NumberField.Units.sum_mult_mul_log u.1
    simp_rw [← hnorm_u]
    simpa using hsum
  have heL_apply (w : {w : InfinitePlace F // w ≠ w₀}) :
      eL (fun i ↦ (e i : ℝ)) w = Real.log (realEmb w.1 ((u.1 : 𝓞 F) : F)) := by
    rw [hlog_eq w.1]
    change (∑ i : Fin r, (e i : ℝ) • (b i : logSpace)) w = _
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← NumberField.Units.logEmbedding_fundSystem F i]
    simp [NumberField.Units.dirichletUnitTheorem.logEmbedding_component]
  have hnorm_e : ‖fun i : Fin r ↦ (e i : ℝ)‖ ≤ Cinv * ‖eL (fun i ↦ (e i : ℝ))‖ := by
    have h1 := eLinv.le_opNorm (eL (fun i ↦ (e i : ℝ)))
    change ‖eL.symm (eL (fun i ↦ (e i : ℝ)))‖ ≤ ‖eLinv‖ * ‖eL (fun i ↦ (e i : ℝ))‖ at h1
    rw [eL.symm_apply_apply] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by dsimp only [Cinv]; linarith) (norm_nonneg _))
  have hex_w : ∃ w : InfinitePlace F,
      ‖eL (fun i ↦ (e i : ℝ))‖ / (g : ℝ) ≤ Real.log (realEmb w ((u.1 : 𝓞 F) : F)) := by
    by_cases h0 : ‖eL (fun i ↦ (e i : ℝ))‖ = 0
    · by_contra! hall
      have hneg : ∑ w : InfinitePlace F, Real.log (realEmb w ((u.1 : 𝓞 F) : F)) < 0 :=
        Finset.sum_neg (fun w _ ↦ by simpa [h0] using hall w) Finset.univ_nonempty
      linarith
    · have hpos : 0 < ‖eL (fun i ↦ (e i : ℝ))‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      obtain ⟨w₁, hw₁⟩ : ∃ w₁ : {w : InfinitePlace F // w ≠ w₀},
          ‖eL (fun i ↦ (e i : ℝ))‖ ≤ |Real.log (realEmb w₁.1 ((u.1 : 𝓞 F) : F))| := by
        have hsup : ‖eL (fun i ↦ (e i : ℝ))‖ =
            ((Finset.univ.sup (fun w : {w : InfinitePlace F // w ≠ w₀} ↦
              ‖eL (fun i ↦ (e i : ℝ)) w‖₊) : NNReal) : ℝ) := Pi.norm_def _
        by_cases hne : (Finset.univ : Finset {w : InfinitePlace F // w ≠ w₀}).Nonempty
        · obtain ⟨w₁, _, hw₁_max⟩ := Finset.exists_mem_eq_sup _ hne
            (fun w : {w : InfinitePlace F // w ≠ w₀} ↦ ‖eL (fun i ↦ (e i : ℝ)) w‖₊)
          refine ⟨w₁, ?_⟩
          rw [hsup, hw₁_max, coe_nnNorm, Real.norm_eq_abs, heL_apply w₁]
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          rw [hsup, hne, Finset.sup_empty, NNReal.bot_eq_zero, NNReal.coe_zero] at hpos
          exact absurd hpos (lt_irrefl 0)
      by_cases hsign : 0 ≤ Real.log (realEmb w₁.1 ((u.1 : 𝓞 F) : F))
      · refine ⟨w₁.1, ?_⟩
        rw [abs_of_nonneg hsign] at hw₁
        have hg1 : (1 : ℝ) ≤ g := Nat.one_le_cast.mpr Fintype.card_pos
        exact (div_le_self (norm_nonneg _) hg1).trans hw₁
      · rw [abs_of_neg (not_le.mp hsign)] at hw₁
        by_contra! hall
        have hsum_lt : ∑ w : InfinitePlace F, Real.log (realEmb w ((u.1 : 𝓞 F) : F)) < 0 := by
          have h1 : ∑ w ∈ Finset.univ.erase w₁.1, Real.log (realEmb w ((u.1 : 𝓞 F) : F)) <
              ((g - 1 : ℕ) : ℝ) * (‖eL (fun i ↦ (e i : ℝ))‖ / (g : ℝ)) := by
            have hcard_er : (Finset.univ.erase w₁.1).card = g - 1 := by simp [g]
            have hne2 : 2 ≤ g := by
              have : 1 ≤ Fintype.card {w : InfinitePlace F // w ≠ w₀} :=
                Fintype.card_pos_iff.mpr ⟨w₁⟩
              omega
            have he : (Finset.univ.erase w₁.1).Nonempty :=
              Finset.card_pos.mp (by omega)
            calc ∑ w ∈ Finset.univ.erase w₁.1, Real.log (realEmb w ((u.1 : 𝓞 F) : F))
                < ∑ _ ∈ Finset.univ.erase w₁.1, (‖eL (fun i ↦ (e i : ℝ))‖ / (g : ℝ)) :=
                  Finset.sum_lt_sum_of_nonempty he fun w _ ↦ hall w
              _ = ((g - 1 : ℕ) : ℝ) * (‖eL (fun i ↦ (e i : ℝ))‖ / (g : ℝ)) := by
                  rw [Finset.sum_const, hcard_er, nsmul_eq_mul]
          rw [(Finset.add_sum_erase Finset.univ _ (Finset.mem_univ w₁.1)).symm]
          have hg_pos : (0 : ℝ) < g := Nat.cast_pos.mpr Fintype.card_pos
          have hle : ((g - 1 : ℕ) : ℝ) ≤ (g : ℝ) := by exact_mod_cast Nat.sub_le g 1
          have hrat : ((g - 1 : ℕ) : ℝ) * (‖eL (fun i ↦ (e i : ℝ))‖ / (g : ℝ)) ≤
              ‖eL (fun i ↦ (e i : ℝ))‖ :=
            (mul_le_mul_of_nonneg_right hle (by positivity)).trans_eq
              (mul_div_cancel₀ _ hg_pos.ne')
          linarith
        linarith
  obtain ⟨w_max, hw_max⟩ := hex_w
  have hsum_abs_le : α * ∑ i : Fin r, ((e i).natAbs : ℝ) ≤
      Real.log (realEmb w_max ((u.1 : 𝓞 F) : F)) := by
    have h1 : ∑ i : Fin r, ((e i).natAbs : ℝ) ≤ ((r : ℝ) + 1) * ‖fun i : Fin r ↦ (e i : ℝ)‖ := by
      calc ∑ i : Fin r, ((e i).natAbs : ℝ)
          ≤ ∑ _ : Fin r, ‖fun i : Fin r ↦ (e i : ℝ)‖ := Finset.sum_le_sum fun i _ ↦ by
            simpa [Real.norm_eq_abs, Int.cast_abs] using
              norm_le_pi_norm (fun j : Fin r ↦ (e j : ℝ)) i
        _ = (r : ℝ) * ‖fun i : Fin r ↦ (e i : ℝ)‖ := by simp
        _ ≤ ((r : ℝ) + 1) * ‖fun i : Fin r ↦ (e i : ℝ)‖ := by
            nlinarith [norm_nonneg (fun i : Fin r ↦ (e i : ℝ))]
    have hg_pos : (0 : ℝ) < g := Nat.cast_pos.mpr Fintype.card_pos
    have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    calc α * ∑ i : Fin r, ((e i).natAbs : ℝ)
        ≤ α * (((r : ℝ) + 1) * (Cinv * ‖eL (fun i ↦ (e i : ℝ))‖)) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hnorm_e hr1.le)) hα_pos.le
      _ = ‖eL (fun i ↦ (e i : ℝ))‖ / (g : ℝ) := by
          dsimp only [α]; field_simp [hCinv_pos.ne', hg_pos.ne', hr1.ne']
      _ ≤ Real.log (realEmb w_max ((u.1 : 𝓞 F) : F)) := hw_max
  have htr_ge : Real.exp (α * ∑ i : Fin r, ((e i).natAbs : ℝ)) ≤
      ∑ w : InfinitePlace F, realEmb w ((u.1 : 𝓞 F) : F) := by
    have hw_pos : 0 < realEmb w_max ((u.1 : 𝓞 F) : F) :=
      NumberField.isTotallyPositive_iff.mp (NumberField.mem_totallyPositiveIntegerUnits.mp u.2)
        w_max (IsTotallyReal.isReal w_max)
    exact (Real.exp_le_exp.mpr hsum_abs_le).trans_eq (Real.exp_log hw_pos) |>.trans
      (Finset.single_le_sum (fun w _ ↦ (NumberField.isTotallyPositive_iff.mp
        (NumberField.mem_totallyPositiveIntegerUnits.mp u.2) w (IsTotallyReal.isReal w)).le)
        (Finset.mem_univ w_max))
  have hinv_eq : (Real.exp (α * ∑ i : Fin r, ((e i).natAbs : ℝ)))⁻¹ =
      ∏ i : Fin r, ρ ^ (e i).natAbs := by
    rw [← Real.exp_neg, ← neg_mul, Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦ by
      dsimp only [ρ]; rw [← Real.exp_natCast_mul]; congr 1; ring
  exact (inv_anti₀ (Real.exp_pos _) htr_ge).trans_eq hinv_eq

/-- Unit-orbit exponential bound: `∑_{u ∈ U} ‖eF (u * ν) z‖ ≤ C_U(ν) * (∏_w Im z_w)^{-1/g}`. -/
theorem tsum_norm_eF_orbit_le {ν : F} (hν : NumberField.IsTotallyPositive ν) :
    ∃ C_U : ℝ, 0 < C_U ∧
      ∀ (U : Subgroup (𝓞 F)ˣ) (_hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F))
        (z : HilbertHalfSpace F),
        Summable (fun u : U ↦ ‖eF (((u.1 : 𝓞 F) : F) * ν) z‖) ∧
        (∑' u : U, ‖eF (((u.1 : 𝓞 F) : F) * ν) z‖) ≤
          C_U * (∏ w : InfinitePlace F, (z w).im) ^ (-(1 : ℝ) / Fintype.card (InfinitePlace F)) := by
  classical
  obtain ⟨c_bal, hc_bal, hbal⟩ := exists_totallyPositiveUnit_balance F
  let g : ℕ := Fintype.card (InfinitePlace F)
  have hS_sum := summable_inv_trace_totPosUnits (F := F)
  let S_tot : ℝ := ∑' v : NumberField.totallyPositiveIntegerUnits (K := F),
    (∑ w : InfinitePlace F, realEmb w ((v.1 : 𝓞 F) : F))⁻¹
  have hS_pos : 0 < S_tot := by
    have h1 : (∑ w : InfinitePlace F, realEmb w ((1 : (𝓞 F)ˣ) : F))⁻¹ ≤ S_tot :=
      hS_sum.le_tsum (⟨1, one_mem _⟩ : NumberField.totallyPositiveIntegerUnits (K := F)) fun v _ ↦
        inv_nonneg.mpr (Finset.sum_nonneg fun w _ ↦ (NumberField.isTotallyPositive_iff.mp
          (NumberField.mem_totallyPositiveIntegerUnits.mp v.2) w (IsTotallyReal.isReal w)).le)
    have hpos : 0 < (∑ w : InfinitePlace F, realEmb w ((1 : (𝓞 F)ˣ) : F))⁻¹ :=
      inv_pos.mpr (Finset.sum_pos (fun w _ ↦ by simp) Finset.univ_nonempty)
    exact lt_of_lt_of_le hpos h1
  have hNν_pos : 0 < ∏ w : InfinitePlace F, realEmb w ν :=
    Finset.prod_pos fun w _ ↦ NumberField.isTotallyPositive_iff.mp hν w (IsTotallyReal.isReal w)
  let C_U : ℝ := (2 * Real.pi * c_bal *
    (∏ w : InfinitePlace F, realEmb w ν) ^ (1 / (g : ℝ)))⁻¹ * S_tot
  have hCU_pos : 0 < C_U := by positivity
  refine ⟨C_U, hCU_pos, fun U hU z ↦ ?_⟩
  let y : InfinitePlace F → ℝ := fun w ↦ realEmb w ν * (z w).im
  have hy_pos : ∀ w, 0 < y w := fun w ↦
    mul_pos (NumberField.isTotallyPositive_iff.mp hν w (IsTotallyReal.isReal w)) (z w).im_pos
  obtain ⟨ε₀, hε₀, hε₀_bal⟩ := hbal y hy_pos
  let G : ℝ := (∏ w : InfinitePlace F, y w) ^ (1 / (g : ℝ))
  have hG_pos : 0 < G := Real.rpow_pos_of_pos (Finset.prod_pos fun w _ ↦ hy_pos w) _
  let ι : U → NumberField.totallyPositiveIntegerUnits (K := F) :=
    fun u ↦ ⟨ε₀⁻¹ * u.1, mul_mem (inv_mem hε₀) (hU u.2)⟩
  have hι_inj : Function.Injective ι :=
    fun u₁ u₂ h ↦ Subtype.ext (mul_left_cancel (congrArg Subtype.val h))
  have hbound (u : U) : ‖eF (((u.1 : 𝓞 F) : F) * ν) z‖ ≤
      (2 * Real.pi * c_bal * G)⁻¹ *
        (∑ w : InfinitePlace F, realEmb w (((ι u).1 : 𝓞 F) : F))⁻¹ := by
    have hnorm : ‖eF (((u.1 : 𝓞 F) : F) * ν) z‖ =
        Real.exp (-2 * Real.pi * ∑ w : InfinitePlace F,
          realEmb w (((u.1 : 𝓞 F) : F) * ν) * (z w).im) := by
      unfold eF; rw [Complex.norm_exp]; congr 1
      rw [Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ ↦ by simp [Complex.mul_re, Complex.mul_im]
    rw [hnorm]
    have hsum_ge : c_bal * G * ∑ w : InfinitePlace F, realEmb w (((ι u).1 : 𝓞 F) : F) ≤
        ∑ w : InfinitePlace F, realEmb w (((u.1 : 𝓞 F) : F) * ν) * (z w).im := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun w _ ↦ ?_
      have hι_pos : 0 < realEmb w (((ι u).1 : 𝓞 F) : F) :=
        NumberField.isTotallyPositive_iff.mp (NumberField.mem_totallyPositiveIntegerUnits.mp (ι u).2)
          w (IsTotallyReal.isReal w)
      have hu_split : realEmb w (((u.1 : 𝓞 F) : F) * ν) * (z w).im =
          realEmb w (((ι u).1 : 𝓞 F) : F) * (realEmb w ((ε₀ : 𝓞 F) : F) * y w) := by
        have hcoe : ((u.1 : 𝓞 F) : F) = ((ε₀ : 𝓞 F) : F) * (((ι u).1 : 𝓞 F) : F) := by
          dsimp only [ι]; rw [← map_mul, ← Units.val_mul, mul_inv_cancel_left]
        rw [hcoe, map_mul, map_mul]; dsimp only [y]; ring
      rw [hu_split, mul_comm (c_bal * G)]
      exact mul_le_mul_of_nonneg_left (hε₀_bal w) hι_pos.le
    set t := 2 * Real.pi * (c_bal * G * ∑ w : InfinitePlace F, realEmb w (((ι u).1 : 𝓞 F) : F))
    have ht_pos : 0 < t := mul_pos (by positivity) (mul_pos (mul_pos hc_bal hG_pos)
      (Finset.sum_pos (fun w _ ↦ NumberField.isTotallyPositive_iff.mp
        (NumberField.mem_totallyPositiveIntegerUnits.mp (ι u).2) w (IsTotallyReal.isReal w))
        Finset.univ_nonempty))
    have hexp_le : Real.exp (-t) ≤ t⁻¹ := by
      rw [Real.exp_neg]; exact inv_anti₀ ht_pos (by linarith [Real.add_one_le_exp t])
    calc Real.exp (-2 * Real.pi * ∑ w : InfinitePlace F,
            realEmb w (((u.1 : 𝓞 F) : F) * ν) * (z w).im)
        ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by dsimp only [t]; nlinarith [Real.pi_pos])
      _ ≤ t⁻¹ := hexp_le
      _ = (2 * Real.pi * c_bal * G)⁻¹ *
            (∑ w : InfinitePlace F, realEmb w (((ι u).1 : 𝓞 F) : F))⁻¹ := by
          dsimp only [t]; rw [← mul_inv]; congr 1; ring
  have hsum_dom : Summable fun u : U ↦
      (2 * Real.pi * c_bal * G)⁻¹ *
        (∑ w : InfinitePlace F, realEmb w (((ι u).1 : 𝓞 F) : F))⁻¹ :=
    (hS_sum.comp_injective hι_inj).mul_left _
  have hsum_eF : Summable fun u : U ↦ ‖eF (((u.1 : 𝓞 F) : F) * ν) z‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound hsum_dom
  refine ⟨hsum_eF, ?_⟩
  have htsum1 : (∑' u : U, ‖eF (((u.1 : 𝓞 F) : F) * ν) z‖) ≤
      (2 * Real.pi * c_bal * G)⁻¹ *
        ∑' u : U, (∑ w : InfinitePlace F, realEmb w (((ι u).1 : 𝓞 F) : F))⁻¹ := by
    rw [← tsum_mul_left]; exact hsum_eF.tsum_le_tsum hbound hsum_dom
  have htsum2 : (∑' u : U,
      (∑ w : InfinitePlace F, realEmb w (((ι u).1 : 𝓞 F) : F))⁻¹) ≤ S_tot := by
    refine le_of_tendsto (hS_sum.comp_injective hι_inj).hasSum (Eventually.of_forall fun s ↦ ?_)
    dsimp only [Function.comp_def]
    rw [← Finset.sum_image (f := fun v : NumberField.totallyPositiveIntegerUnits (K := F) ↦
      (∑ w : InfinitePlace F, realEmb w ((v.1 : 𝓞 F) : F))⁻¹) (g := ι)
      (fun a _ b _ h ↦ hι_inj h)]
    exact hS_sum.sum_le_tsum (s.image ι) fun v _ ↦ inv_nonneg.mpr (Finset.sum_nonneg fun w _ ↦
      (NumberField.isTotallyPositive_iff.mp (NumberField.mem_totallyPositiveIntegerUnits.mp v.2)
        w (IsTotallyReal.isReal w)).le)
  have hG_inv : (2 * Real.pi * c_bal * G)⁻¹ =
      (2 * Real.pi * c_bal * (∏ w : InfinitePlace F, realEmb w ν) ^ (1 / (g : ℝ)))⁻¹ *
        (∏ w : InfinitePlace F, (z w).im) ^ (-(1 : ℝ) / (g : ℝ)) := by
    have hprod : ∏ w : InfinitePlace F, y w =
        (∏ w : InfinitePlace F, realEmb w ν) * ∏ w : InfinitePlace F, (z w).im :=
      Finset.prod_mul_distrib
    have hG_eq : G = (∏ w : InfinitePlace F, realEmb w ν) ^ (1 / (g : ℝ)) *
        (∏ w : InfinitePlace F, (z w).im) ^ (1 / (g : ℝ)) := by
      dsimp only [G]; rw [hprod, Real.mul_rpow hNν_pos.le (prod_im_pos z).le]
    rw [hG_eq, ← mul_assoc, mul_inv, ← Real.rpow_neg (prod_im_pos z).le, neg_div]
  calc (∑' u : U, ‖eF (((u.1 : 𝓞 F) : F) * ν) z‖)
      ≤ (2 * Real.pi * c_bal * G)⁻¹ * S_tot :=
        htsum1.trans (mul_le_mul_of_nonneg_left htsum2 (by positivity))
    _ = C_U * (∏ w : InfinitePlace F, (z w).im) ^ (-(1 : ℝ) / (g : ℝ)) := by
      rw [hG_inv]; dsimp only [C_U]; ring

end PoincareBounds

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
