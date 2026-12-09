module

public import Lib.HilbertModularForms.Eisenstein.Analytic.SignedCharMod
public import Lib.HilbertModularForms.Eisenstein.Analytic.WhittakerOrbitHelpers
import Lib.Adelic.Adeles.Basic
import Lib.HilbertModularForms.Eisenstein.Analytic.InnerLatticeSum
import Lib.HilbertModularForms.Eisenstein.Analytic.PartialSeriesConvergence
import Lib.HilbertModularForms.Eisenstein.Analytic.PartialSeriesPoisson
import Lib.HilbertModularForms.Eisenstein.Analytic.WhittakerOrbitBalance
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.TypeStar

/-!
# Fourier decomposition of `partialEis` into `orbitZetaSum` and `partialEisNonconstCont`

Combines `partialEis_split_zero_nonzero`, `innerLatticeSum_eq_poisson`, and
`xiIntegral_eq_xiContinued` to prove `partialEis_eq_orbitZeta_add_nonconst`.
-/

@[expose] public section
noncomputable section

open Complex Filter IsDedekindDomain NumberField TauCeti.GlobalNumberFields UpperHalfPlane
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
private theorem absNorm_le_norm_of_mem {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {x : F}
    (hx : x ∈ (I : FractionalIdeal (𝓞 F)⁰ F)) (hx0 : x ≠ 0) :
    ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ≤ |(Algebra.norm ℚ x : ℝ)| := by
  have hle1 : FractionalIdeal.spanSingleton (𝓞 F)⁰ x * ((I⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (FractionalIdeal.spanSingleton_le_iff_mem.mpr hx) bot_le).trans_eq
      (by rw [Units.val_inv_eq_inv_val, mul_inv_cancel₀ (Units.ne_zero I)])
  obtain ⟨J, hJ⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hle1
  have hJ0 : J ≠ ⊥ := fun hb ↦ (mul_eq_zero.mp (by rw [← hJ, hb, FractionalIdeal.coeIdeal_bot])).elim
    (fun h ↦ hx0 (FractionalIdeal.spanSingleton_eq_zero_iff.mp h)) (Units.ne_zero I⁻¹)
  have h1 : (1 : ℚ) ≤ FractionalIdeal.absNorm (↑J : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [FractionalIdeal.coeIdeal_absNorm]; exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hJ0))
  rw [hJ, map_mul, FractionalIdeal.absNorm_span_singleton] at h1
  have hIpos : (0 : ℚ) < FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) :=
    lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _) (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero I)))
  have hprod : FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) *
      FractionalIdeal.absNorm ((I⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) = 1 := by
    rw [← map_mul, Units.val_inv_eq_inv_val, mul_inv_cancel₀ (Units.ne_zero I), FractionalIdeal.absNorm_one]
  exact_mod_cast (by have hm := mul_le_mul_of_nonneg_left h1 hIpos.le; rwa [mul_one, mul_left_comm, hprod, mul_one] at hm)

omit [NumberField.IsTotallyReal F] in
private theorem exists_unit_ideal_containing (L : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (u₀ : F) :
    ∃ I : (FractionalIdeal (𝓞 F)⁰ F)ˣ,
      ∀ x : F, x - u₀ ∈ (L : FractionalIdeal (𝓞 F)⁰ F) → x ∈ (I : FractionalIdeal (𝓞 F)⁰ F) := by
  let J := (L : FractionalIdeal (𝓞 F)⁰ F) ⊔ FractionalIdeal.spanSingleton (𝓞 F)⁰ u₀
  refine ⟨Units.mk0 J (fun hb ↦ (Units.ne_zero L) (le_bot_iff.mp (le_sup_left.trans hb.le))), fun x hx ↦ ?_⟩
  simpa using (J : Submodule (𝓞 F) F).add_mem ((le_sup_left : (L : FractionalIdeal (𝓞 F)⁰ F) ≤ J) hx)
    ((le_sup_right : FractionalIdeal.spanSingleton (𝓞 F)⁰ u₀ ≤ J) (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ u₀))

private theorem exists_unit_balance (F : Type*) [Field F] [NumberField F] [NumberField.IsTotallyReal F] :
    ∃ c : ℝ, 0 < c ∧ ∀ y : InfinitePlace F → ℝ, (∀ w, 0 < y w) →
      ∃ ε : (𝓞 F)ˣ, ∀ w : InfinitePlace F,
        c * (∏ v : InfinitePlace F, y v) ^ (1 / (Fintype.card (InfinitePlace F) : ℝ)) ≤
          |realEmb w ((ε : 𝓞 F) : F)| * y w := by
  classical
  let m := NumberField.Units.rank F; let εi : Fin m → (𝓞 F)ˣ := NumberField.Units.fundSystem F
  let vi : Fin m → (InfinitePlace F → ℝ) := fun i w ↦ Real.log (w ((εi i : 𝓞 F) : F))
  have hvi_sum : ∀ i, ∑ w : InfinitePlace F, vi i w = 0 := fun i ↦ by simpa [vi] using NumberField.Units.sum_mult_mul_log (εi i)
  let w₀ := NumberField.Units.dirichletUnitTheorem.w₀ (K := F)
  let res : (InfinitePlace F → ℝ) →ₗ[ℝ] NumberField.Units.dirichletUnitTheorem.logSpace F :=
    { toFun := fun f w ↦ f w.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hspan : Submodule.span ℝ (Set.range (fun i ↦ res (vi i))) = ⊤ := by
    rw [eq_top_iff, ← NumberField.Units.dirichletUnitTheorem.unitLattice_span_eq_top F, Submodule.span_le]
    rintro x hx; obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp
      ((NumberField.Units.basisUnitLattice F).mem_span (⟨x, hx⟩ : NumberField.Units.unitLattice F))
    refine Submodule.span_le.mpr ?_ ((Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨fun i ↦ (c i : ℝ), by
      ext w; simpa [Finset.sum_apply, zsmul_eq_mul] using congrFun (congrArg Subtype.val hc) w⟩)
    rintro _ ⟨i, rfl⟩
    have hres : res (vi i) = (NumberField.Units.basisUnitLattice F i : NumberField.Units.dirichletUnitTheorem.logSpace F) := by
      ext w; rw [← NumberField.Units.logEmbedding_fundSystem F i, NumberField.Units.dirichletUnitTheorem.logEmbedding_component]
      simp [res, vi, InfinitePlace.mult, IsTotallyReal.isReal w.1]; rfl
    dsimp only; rw [← hres]; exact Submodule.subset_span (Set.mem_range_self i)
  let B : ℝ := ∑ i : Fin m, ∑ w : InfinitePlace F, |vi i w|
  refine ⟨Real.exp (-B), Real.exp_pos _, fun y hy ↦ ?_⟩
  let n : ℕ := Fintype.card (InfinitePlace F); let G : ℝ := (∏ v : InfinitePlace F, y v) ^ (1 / (n : ℝ))
  have hGpos : 0 < G := Real.rpow_pos_of_pos (Finset.prod_pos fun v _ ↦ hy v) _
  let z : InfinitePlace F → ℝ := fun w ↦ Real.log (y w / G)
  have hz_sum : ∑ w : InfinitePlace F, z w = 0 := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hlogG : Real.log G = (1 / (n : ℝ)) * ∑ v : InfinitePlace F, Real.log (y v) := by
      rw [Real.log_rpow (Finset.prod_pos fun v _ ↦ hy v), Real.log_prod fun v _ ↦ (hy v).ne']
    simp_rw [z, Real.log_div (hy _).ne' hGpos.ne', Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hlogG]
    change (∑ w, Real.log (y w)) - (n : ℝ) * ((1 / (n : ℝ)) * ∑ v, Real.log (y v)) = 0
    rw [← mul_assoc, mul_one_div_cancel hn0, one_mul, sub_self]
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    (hspan ▸ Submodule.mem_top : res z ∈ Submodule.span ℝ (Set.range (fun i ↦ res (vi i))))
  have hz_eq : z = ∑ i : Fin m, r i • vi i := by
    ext w; by_cases hw : w = w₀
    · subst hw; have hsum_vi : ∑ u : InfinitePlace F, (∑ i : Fin m, r i • vi i) u = 0 := by
        simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun i _ ↦ by rw [← Finset.mul_sum, hvi_sum i, mul_zero]
      have hz' := hz_sum; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ w₀)] at hz' hsum_vi
      have hcompl : ∑ u ∈ Finset.univ.erase w₀, z u = ∑ u ∈ Finset.univ.erase w₀, (∑ i : Fin m, r i • vi i) u :=
        Finset.sum_congr rfl fun u hu ↦ by simpa [res, Finset.sum_apply] using (congrFun hr ⟨u, Finset.ne_of_mem_erase hu⟩).symm
      linarith
    · simpa [res, Finset.sum_apply] using (congrFun hr ⟨w, hw⟩).symm
  let k : Fin m → ℤ := fun i ↦ -⌊r i⌋; let ε : (𝓞 F)ˣ := ∏ i : Fin m, εi i ^ k i
  refine ⟨ε, fun w ↦ ?_⟩
  have habs_w : ∀ u : (𝓞 F)ˣ, |realEmb w ((u : 𝓞 F) : F)| = w ((u : 𝓞 F) : F) := fun u ↦ by
    rw [← Real.norm_eq_abs, ← InfinitePlace.norm_embedding_of_isReal (IsTotallyReal.isReal w)]; rfl
  have heps_pos : 0 < |realEmb w ((ε : 𝓞 F) : F)| := abs_pos.mpr ((map_ne_zero _).mpr (RingOfIntegers.coe_ne_zero_iff.mpr ε.ne_zero))
  have hlog_eps : Real.log |realEmb w ((ε : 𝓞 F) : F)| = ∑ i : Fin m, (k i : ℝ) * vi i w := by
    let φw : (𝓞 F)ˣ →* ℝˣ := Units.map ((realEmb w).toMonoidHom.comp (algebraMap (𝓞 F) F).toMonoidHom)
    have hzpow : ∀ (u : ℝˣ) (a : ℤ), Real.log |((u ^ a : ℝˣ) : ℝ)| = (a : ℝ) * Real.log |(u : ℝ)| := fun u a ↦ by
      cases a with | ofNat n => simp [Real.log_pow] | negSucc n => simp [Real.log_pow, Real.log_inv]; ring
    have hφ : ∀ i, |(φw (εi i) : ℝ)| = w ((εi i : 𝓞 F) : F) := fun i ↦ habs_w (εi i)
    change Real.log |(φw ε : ℝ)| = _; rw [map_prod, Units.coe_prod, Finset.abs_prod, Real.log_prod fun i _ ↦ abs_ne_zero.mpr (φw (εi i ^ k i)).ne_zero]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_zpow, hzpow, hφ i]
  have hdiff : Real.log (|realEmb w ((ε : 𝓞 F) : F)| * y w / G) = ∑ i : Fin m, (r i + (k i : ℝ)) * vi i w := by
    rw [mul_div_assoc, Real.log_mul heps_pos.ne' (div_pos (hy w) hGpos).ne', hlog_eps]
    change (∑ i : Fin m, (k i : ℝ) * vi i w) + z w = _; rw [hz_eq]; simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have habs : |Real.log (|realEmb w ((ε : 𝓞 F) : F)| * y w / G)| ≤ B := by
    rw [hdiff]; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hik : |r i + (k i : ℝ)| ≤ 1 := abs_le.mpr ⟨by have := Int.floor_le (r i); simp only [k, Int.cast_neg]; linarith,
      by have := Int.lt_floor_add_one (r i); simp only [k, Int.cast_neg]; linarith⟩
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hik).trans (Finset.single_le_sum (fun u _ ↦ abs_nonneg (vi i u)) (Finset.mem_univ w))
  have hbound := neg_le.mp ((neg_le_abs _).trans habs)
  rw [← Real.exp_le_exp, Real.exp_log (div_pos (mul_pos heps_pos (hy w)) hGpos)] at hbound
  exact (le_div_iff₀ hGpos).mp hbound

private theorem summable_orbitZetaSum {k : ℤ} {U : Subgroup (𝓞 F)ˣ} (hU : U.FiniteIndex)
    (L : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (v₀ : F) {s : ℂ} (hs : 1 < 2 * s.re + (k : ℝ)) :
    letI : MulAction U F := diagUnitActionF U
    open Classical in
    Summable fun q : Quotient (MulAction.orbitRel U F) ↦
      if Quotient.out q ≠ 0 ∧ Quotient.out q - v₀ ∈ (L : FractionalIdeal (𝓞 F)⁰ F) then
        ∏ w : InfinitePlace F, (realEmb w (Quotient.out q) : ℂ) ^ (-k) *
          ((|realEmb w (Quotient.out q)| ^ (2 : ℕ) : ℝ) : ℂ) ^ (-s) else 0 := by
  let _ : MulAction U F := diagUnitActionF U; classical
  obtain ⟨I₁, hI₁⟩ := exists_unit_ideal_containing L v₀
  have hI_pos : (0 : ℝ) < (FractionalIdeal.absNorm (I₁ : FractionalIdeal (𝓞 F)⁰ F) : ℚ) :=
    Rat.cast_pos.mpr (lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _) (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero I₁))))
  let δ : ℝ := (FractionalIdeal.absNorm (I₁ : FractionalIdeal (𝓞 F)⁰ F) : ℚ)
  have : Finite ((𝓞 F)ˣ ⧸ U) := @Subgroup.finite_quotient_of_finiteIndex _ _ U hU
  let : Fintype ((𝓞 F)ˣ ⧸ U) := Fintype.ofFinite _
  let cR : ℝ := Finset.univ.inf' Finset.univ_nonempty fun q : (𝓞 F)ˣ ⧸ U ↦
    Finset.univ.inf' Finset.univ_nonempty fun w : InfinitePlace F ↦ |realEmb w (((Quotient.out q)⁻¹ : (𝓞 F)ˣ) : F)|
  have hcRpos : 0 < cR := (Finset.lt_inf'_iff _).mpr fun q _ ↦ (Finset.lt_inf'_iff _).mpr fun w _ ↦
    abs_pos.mpr ((map_ne_zero _).mpr (RingOfIntegers.coe_ne_zero_iff.mpr (Quotient.out q)⁻¹.ne_zero))
  obtain ⟨c_bal, hc_bal, hbal⟩ := exists_unit_balance F
  let δ' : ℝ := cR * c_bal * δ ^ (1 / (Fintype.card (InfinitePlace F) : ℝ))
  have hδ'pos : 0 < δ' := mul_pos (mul_pos hcRpos hc_bal) (Real.rpow_pos_of_pos hI_pos _)
  let σ : ℝ := 2 * s.re + (k : ℝ); let K : ℝ := (δ'⁻¹ + 1) ^ σ; let M : ℝ := K ^ Fintype.card (InfinitePlace F)
  let G : ↥(I₁ : FractionalIdeal (𝓞 F)⁰ F) → ℝ := fun u ↦ M * ∏ w : InfinitePlace F, (1 + |realEmb w u.1|) ^ (-σ)
  have hG : Summable G := (summable_prod_inv_one_add_abs_rpow I₁ hs).mul_left M
  have hstep : ∀ q : Quotient (MulAction.orbitRel U F),
      (Quotient.out q ≠ 0 ∧ Quotient.out q - v₀ ∈ (L : FractionalIdeal (𝓞 F)⁰ F)) →
      ∃ p' : ↥(I₁ : FractionalIdeal (𝓞 F)⁰ F), (⟦p'.1⟧ : Quotient (MulAction.orbitRel U F)) = q ∧
        ‖∏ w : InfinitePlace F, (realEmb w (Quotient.out q) : ℂ) ^ (-k) * ((|realEmb w (Quotient.out q)| ^ (2 : ℕ) : ℝ) : ℂ) ^ (-s)‖ ≤ G p' := by
    intro q ⟨hp0, hpL⟩; let p := Quotient.out q; let y : InfinitePlace F → ℝ := fun w ↦ |realEmb w p|
    obtain ⟨ε₀, hε₀bal⟩ := hbal y fun w ↦ abs_pos.mpr ((map_ne_zero _).mpr hp0)
    obtain ⟨hU_rep, hq₀⟩ := QuotientGroup.mk_out_eq_mul U ε₀; let ε : U := hU_rep⁻¹
    have hε_eq : (ε : (𝓞 F)ˣ) = (Quotient.out (ε₀ : (𝓞 F)ˣ ⧸ U))⁻¹ * ε₀ := by rw [hq₀, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]; rfl
    let p' : F := ((ε.1 : 𝓞 F) : F) * p
    have hp'I : p' ∈ (I₁ : FractionalIdeal (𝓞 F)⁰ F) := by
      simpa [p', Algebra.smul_def] using ((I₁ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem (ε.1 : 𝓞 F) (hI₁ p hpL)
    have hp'0 : p' ≠ 0 := mul_ne_zero (RingOfIntegers.coe_ne_zero_iff.mpr ε.1.ne_zero) hp0
    refine ⟨⟨p', hp'I⟩, (Quotient.out_eq q ▸ Quotient.sound ⟨ε, rfl⟩), ?_⟩
    have hunit_prod : ∀ u : (𝓞 F)ˣ, ∏ w : InfinitePlace F, |realEmb w ((u : 𝓞 F) : F)| = 1 := fun u ↦ by
      rw [← Finset.abs_prod, prod_realEmb_eq_norm]
      rcases Int.isUnit_iff.mp (u.isUnit.map (Algebra.norm ℤ)) with hN | hN <;> simp [← Algebra.coe_norm_int (K := F) (u : 𝓞 F), hN]
    have hδ_y : δ ≤ ∏ w : InfinitePlace F, y w := by
      have hnp : ∏ w : InfinitePlace F, |realEmb w p'| = ∏ w : InfinitePlace F, y w := by
        simp_rw [p', map_mul, abs_mul, Finset.prod_mul_distrib, hunit_prod ε.1, one_mul]; rfl
      rw [← hnp, ← Finset.abs_prod, prod_realEmb_eq_norm]; exact absNorm_le_norm_of_mem hp'I hp'0
    have hp'lb : ∀ w : InfinitePlace F, δ' ≤ |realEmb w p'| := fun w ↦ by
      have hcR_w : cR ≤ |realEmb w (((Quotient.out (ε₀ : (𝓞 F)ˣ ⧸ U))⁻¹ : (𝓞 F)ˣ) : F)| :=
        le_trans (Finset.inf'_le _ (Finset.mem_univ (ε₀ : (𝓞 F)ˣ ⧸ U))) (Finset.inf'_le _ (Finset.mem_univ w))
      have hmul : |realEmb w ((ε.1 : 𝓞 F) : F)| = |realEmb w (((Quotient.out (ε₀ : (𝓞 F)ˣ ⧸ U))⁻¹ : (𝓞 F)ˣ) : F)| * |realEmb w ((ε₀ : 𝓞 F) : F)| := by
        have hcoe : ((ε.1 : 𝓞 F) : F) = (((Quotient.out (ε₀ : (𝓞 F)ˣ ⧸ U))⁻¹ : (𝓞 F)ˣ) : F) * ((ε₀ : 𝓞 F) : F) := by rw [hε_eq, Units.val_mul]; simp
        rw [hcoe, map_mul, abs_mul]
      calc δ' = cR * (c_bal * δ ^ (1 / (Fintype.card (InfinitePlace F) : ℝ))) := by dsimp only [δ']; ring
        _ ≤ cR * (c_bal * (∏ v : InfinitePlace F, y v) ^ (1 / (Fintype.card (InfinitePlace F) : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hI_pos.le hδ_y (by positivity)) hc_bal.le) hcRpos.le
        _ ≤ cR * (|realEmb w ((ε₀ : 𝓞 F) : F)| * y w) := mul_le_mul_of_nonneg_left (hε₀bal w) hcRpos.le
        _ ≤ |realEmb w (((Quotient.out (ε₀ : (𝓞 F)ˣ ⧸ U))⁻¹ : (𝓞 F)ˣ) : F)| * (|realEmb w ((ε₀ : 𝓞 F) : F)| * y w) :=
            mul_le_mul_of_nonneg_right hcR_w (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = |realEmb w p'| := by rw [← mul_assoc, ← hmul]; simp [p', map_mul, abs_mul, y]
    have hnorm_p : ‖∏ w : InfinitePlace F, (realEmb w p : ℂ) ^ (-k) * ((|realEmb w p| ^ (2 : ℕ) : ℝ) : ℂ) ^ (-s)‖ =
        ∏ w : InfinitePlace F, |realEmb w p'| ^ (-σ) := by
      rw [norm_prod]
      have h1 : ∏ w : InfinitePlace F, ‖(realEmb w p : ℂ) ^ (-k) * ((|realEmb w p| ^ (2 : ℕ) : ℝ) : ℂ) ^ (-s)‖ =
          ∏ w : InfinitePlace F, |realEmb w p| ^ (-σ) := Finset.prod_congr rfl fun w _ ↦ by
        simpa [Complex.norm_real, Real.norm_eq_abs, σ] using norm_eisTerm_factor_eq (k := k) (s := s) (Complex.ofReal_ne_zero.mpr ((map_ne_zero _).mpr hp0))
      have hprod_rpow : ∀ (S : Finset (InfinitePlace F)) (f : InfinitePlace F → ℝ), (∀ w ∈ S, 0 ≤ f w) → ∏ w ∈ S, (f w) ^ (-σ) = (∏ w ∈ S, f w) ^ (-σ) := by
        intro S f hf; induction S using Finset.induction_on with
        | empty => simp
        | @insert a s has ih =>
          rw [Finset.prod_insert has, Finset.prod_insert has, ih (fun w hw ↦ hf w (Finset.mem_insert_of_mem hw)),
            Real.mul_rpow (hf a (Finset.mem_insert_self a s)) (Finset.prod_nonneg fun w hw ↦ hf w (Finset.mem_insert_of_mem hw))]
      have h2 : ∏ w : InfinitePlace F, |realEmb w p'| ^ (-σ) = ∏ w : InfinitePlace F, |realEmb w p| ^ (-σ) := by
        simp_rw [p', map_mul, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), Finset.prod_mul_distrib,
          hprod_rpow Finset.univ _ (fun _ _ ↦ abs_nonneg _), hunit_prod ε.1, Real.one_rpow, one_mul]
      rw [h1, h2]
    rw [hnorm_p]
    calc ∏ w : InfinitePlace F, |realEmb w p'| ^ (-σ)
        ≤ ∏ w : InfinitePlace F, (K * (1 + |realEmb w p'|) ^ (-σ)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun w _ ↦ by
            have hδ1 : 1 ≤ δ'⁻¹ * |realEmb w p'| := by rw [inv_mul_eq_div, le_div_iff₀ hδ'pos, one_mul]; exact hp'lb w
            have hr := Real.rpow_le_rpow_of_nonpos (by positivity) (show 1 + |realEmb w p'| ≤ (δ'⁻¹ + 1) * |realEmb w p'| by linarith) (by dsimp [σ]; linarith : -σ ≤ 0)
            rw [Real.mul_rpow (by positivity) (abs_nonneg _)] at hr
            calc |realEmb w p'| ^ (-σ) = K * ((δ'⁻¹ + 1) ^ (-σ) * |realEmb w p'| ^ (-σ)) := by
                  dsimp only [K]; rw [← mul_assoc, ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, one_mul]
              _ ≤ K * (1 + |realEmb w p'|) ^ (-σ) := mul_le_mul_of_nonneg_left hr (by positivity)
      _ = G ⟨p', hp'I⟩ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  let S := {q : Quotient (MulAction.orbitRel U F) | Quotient.out q ≠ 0 ∧ Quotient.out q - v₀ ∈ (L : FractionalIdeal (𝓞 F)⁰ F)}
  let f₀ : Quotient (MulAction.orbitRel U F) → ℂ := fun q ↦
    ∏ w : InfinitePlace F, (realEmb w (Quotient.out q) : ℂ) ^ (-k) * ((|realEmb w (Quotient.out q)| ^ (2 : ℕ) : ℝ) : ℂ) ^ (-s)
  choose rep hrep_orb hrep_le using fun q : S ↦ hstep q.1 q.2
  have hS : Summable (fun q : S ↦ ‖f₀ q.1‖) :=
    (hG.comp_injective fun q₁ q₂ heq ↦ Subtype.ext (by rw [← hrep_orb q₁, ← hrep_orb q₂, heq])).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hrep_le
  exact (((summable_subtype_iff_indicator (f := fun q ↦ ‖f₀ q‖) (s := S)).mp hS).congr fun q ↦ by
    by_cases hq : q ∈ S
    · rw [Set.indicator_of_mem hq]; dsimp only [f₀]; split_ifs with h1
      · rfl
      · exact absurd hq h1
    · rw [Set.indicator_of_notMem hq]; split_ifs with h1
      · exact absurd h1 hq
      · simp).of_norm

private theorem xiContinued_zero_factor (k : ℤ) {s : ℂ} (hs : s ≠ 0) {y : ℝ} (hy : 0 < y) {u : ℝ} (hu : u ≠ 0) :
    xiContinued k s (u * y) 0 = xiZeroCont k s y * ((u : ℂ) ^ (-k) * ((|u| ^ (2 : ℕ) : ℝ) : ℂ) ^ (-(s - 1 / 2))) := by
  have habs : ((|u| ^ (2 : ℕ) : ℝ) : ℂ) ^ (-(s - 1 / 2)) = ((|u| : ℝ) : ℂ) ^ (1 - 2 * s) := by
    rw [pow_two, Complex.ofReal_mul, Complex.ofReal_mul_cpow (abs_nonneg u), ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hu))]
    congr 1; ring
  have hscale : ∀ {r : ℝ}, 0 < r → xiZeroCont k s (r * y) =
      xiZeroCont k s y * (r : ℂ) ^ (if k = 1 then -2 * s else 1 - (k : ℂ) - 2 * s) := fun {r} hr ↦ by
    simp only [xiZeroCont]; split_ifs with hk1
    · rw [show 2 * (r * y) = r * (2 * y) by ring, Complex.ofReal_mul, Complex.ofReal_mul_cpow hr.le]; ring
    · rw [show 2 * (r * y) = r * (2 * y) by ring, Complex.ofReal_mul, Complex.ofReal_mul_cpow hr.le]; ring
  rw [habs]; rcases lt_or_gt_of_ne hu with hu_neg | hu_pos
  · have huy : u * y < 0 := mul_neg_of_neg_of_pos hu_neg hy
    have hneg : -(u * y) = |u| * y := by rw [abs_of_neg hu_neg]; ring
    have hu_zpow : (u : ℂ) ^ (-k) = (-1 : ℂ) ^ k * ((|u| : ℝ) : ℂ) ^ (-k) := by
      rw [show (u : ℂ) = (-1 : ℂ) * ((|u| : ℝ) : ℂ) by rw [abs_of_neg hu_neg]; push_cast; ring, mul_zpow, zpow_neg, ← inv_zpow, inv_neg, inv_one]
    have hpow : ((|u| : ℝ) : ℂ) ^ (-k) * ((|u| : ℝ) : ℂ) ^ (1 - 2 * s) = ((|u| : ℝ) : ℂ) ^ (if k = 1 then -2 * s else 1 - (k : ℂ) - 2 * s) := by
      rw [← Complex.cpow_intCast ((|u| : ℝ) : ℂ) (-k), ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hu))]
      split_ifs with hk1 <;> [subst hk1; skip] <;> congr 1 <;> push_cast <;> ring
    simp only [xiContinued, huy.ne, huy.not_gt, ↓reduceIte, hneg]; rw [hscale (abs_pos.mpr hu), hu_zpow, mul_assoc ((-1 : ℂ) ^ k), hpow]; ring
  · have huy : 0 < u * y := mul_pos hu_pos hy
    have hpow : (u : ℂ) ^ (-k) * (u : ℂ) ^ (1 - 2 * s) = (u : ℂ) ^ (if k = 1 then -2 * s else 1 - (k : ℂ) - 2 * s) := by
      rw [← Complex.cpow_intCast (u : ℂ) (-k), ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hu_pos.ne')]
      split_ifs with hk1 <;> [subst hk1; skip] <;> congr 1 <;> push_cast <;> ring
    simp only [xiContinued, huy.ne', huy, ↓reduceIte]; rw [hscale hu_pos, abs_of_pos hu_pos, hpow]

/-- Exact Fourier decomposition of `partialEis` into `u = 0`, `u ≠ 0 ∧ t = 0`, and
`partialEisNonconstCont` on `Re(s) > 0, Re(2s + k) > 2`. -/
theorem partialEis_eq_orbitZeta_add_nonconst {k : ℤ} (hk : 1 ≤ k) {U : Subgroup (𝓞 F)ˣ}
    (hU : U.FiniteIndex) (hUk : ∀ ε ∈ U, (Algebra.norm ℚ ((ε : 𝓞 F) : F)) ^ k = 1)
    {L₁ L₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {u₀ v₀ : F}
    (hU1 : ∀ ε ∈ U, (((ε : 𝓞 F) : F) - 1) * u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F))
    (hU2 : ∀ ε ∈ U, (((ε : 𝓞 F) : F) - 1) * v₀ ∈ (L₂ : FractionalIdeal (𝓞 F)⁰ F))
    (z : HilbertHalfSpace F) {s : ℂ} (hs : 0 < s.re) (hks : 2 < 2 * s.re + (k : ℝ)) :
    open Classical in
    partialEis k U L₁ L₂ u₀ v₀ z s =
      (if u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F) then orbitZetaSum k U L₂ v₀ s else 0) +
      (idealCovolume L₂ : ℂ)⁻¹ * (∏ w : InfinitePlace F, xiZeroCont k s (z w).im) *
        orbitZetaSum k U L₁ u₀ (s - 1 / 2) +
      partialEisNonconstCont k U L₁ L₂ u₀ v₀ z s := by
  let _ : MulAction U F := diagUnitActionF U; classical
  rw [partialEis_split_zero_nonzero hU hUk hU1 hU2 z hks]
  have hzero : (if u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F) then
      ∑' q : Quotient (MulAction.orbitRel U F), if Quotient.out q - v₀ ∈ (L₂ : FractionalIdeal (𝓞 F)⁰ F) then eisTerm k s 0 (Quotient.out q) z else 0 else 0) =
      if u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F) then orbitZetaSum k U L₂ v₀ s else 0 := by
    split_ifs with hu₀
    · refine tsum_congr fun q ↦ ?_
      by_cases hq0 : Quotient.out q = 0
      · simp [hq0, eisTerm]
      · by_cases hqL : Quotient.out q - v₀ ∈ (L₂ : FractionalIdeal (𝓞 F)⁰ F)
        · simp only [hq0, hqL, eisTerm, ne_eq, not_false_eq_true, and_self, ↓reduceIte, true_and, map_zero, Complex.ofReal_zero, zero_mul, zero_add, Complex.norm_real, Real.norm_eq_abs]
        · simp [hqL]
    · rfl
  let Q := Quotient (MulAction.orbitRel U F); let D₂ := {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (L₂ : FractionalIdeal (𝓞 F)⁰ F)}
  let P : Q → Prop := fun q ↦ Quotient.out q ≠ 0 ∧ Quotient.out q - u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F)
  let g : Q → D₂ → ℂ := fun q t ↦ archFourierCont k s (Quotient.out q) t.1 z * Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F (t.1 * v₀) : ℚ) : ℂ))
  obtain ⟨M, hM_sum, hM_bd⟩ := exists_summable_bound_archFourierCont hk hU hUk hU1 z (σ₀ := s.re) (R := ‖s‖) (by linarith) (L₂ := L₂)
  let H : Q × D₂ → ℂ := fun qt ↦ if P qt.1 ∧ qt.2.1 ≠ 0 then g qt.1 qt.2 else 0
  have hH_sum : Summable H := by
    refine (hM_sum.norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ⟨q, t⟩ ↦ ?_).of_norm
    dsimp only [H]; split_ifs with hqt
    · rw [norm_mul, show ‖Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F (t.1 * v₀) : ℚ) : ℂ))‖ = 1 from by
          rw [show (2 : ℂ) * Real.pi * Complex.I * ((Algebra.trace ℚ F (t.1 * v₀) : ℚ) : ℂ) = (((2 * Real.pi * (Algebra.trace ℚ F (t.1 * v₀) : ℚ) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I], mul_one]
      exact (hM_bd s q t le_rfl le_rfl hqt.1 hqt.2).trans (le_abs_self _)
    · simp
  have hH_t : ∀ q : Q, Summable fun t : D₂ ↦ H (q, t) := fun q ↦ hH_sum.comp_injective fun _ _ h ↦ (Prod.ext_iff.mp h).2
  have hH_q : Summable fun q : Q ↦ ∑' t : D₂, H (q, t) :=
    (hH_sum.comp_injective fun ⟨q₁, t₁⟩ ⟨q₂, t₂⟩ h ↦ by cases h; rfl : Summable fun x : (q : Q) × D₂ ↦ H (x.1, x.2)).sigma
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs
  have hks1 : 1 < (k : ℝ) + 2 * s.re := by linarith
  have hks_sub : 1 < 2 * (s - 1 / 2).re + (k : ℝ) := by simp; linarith
  let c₀ : ℂ := (idealCovolume L₂ : ℂ)⁻¹; let Z₀ : ℂ := ∏ w : InfinitePlace F, xiZeroCont k s (z w).im
  let orbTerm : Q → ℂ := fun q ↦ if P q then ∏ w : InfinitePlace F, (realEmb w (Quotient.out q) : ℂ) ^ (-k) * ((|realEmb w (Quotient.out q)| ^ (2 : ℕ) : ℝ) : ℂ) ^ (-(s - 1 / 2)) else 0
  have horb_sum : Summable fun q : Q ↦ c₀ * Z₀ * orbTerm q := (summable_orbitZetaSum hU L₁ u₀ hks_sub).const_smul (c₀ * Z₀)
  have hnon_sum : Summable fun q : Q ↦ c₀ * ∑' t : D₂, H (q, t) := hH_q.const_smul c₀
  have hinner : ∀ q : Q, (if P q then innerLatticeSum k L₂ (Quotient.out q) v₀ z s else 0) = c₀ * Z₀ * orbTerm q + c₀ * ∑' t : D₂, H (q, t) := fun q ↦ by
    by_cases hq : P q
    · have hu : Quotient.out q ≠ 0 := hq.1; have hpo := innerLatticeSum_eq_poisson L₂ hu v₀ z hks
      have harch : ∀ t : D₂, archFourierCoeff k s (Quotient.out q) t.1 z = archFourierCont k s (Quotient.out q) t.1 z := fun t ↦ by
        simp only [archFourierCoeff, archFourierCont]; congr 1
        exact Finset.prod_congr rfl fun w _ ↦ xiIntegral_eq_xiContinued hk (mul_ne_zero ((map_ne_zero _).mpr hu) (z w).im_pos.ne') (realEmb w t.1) hs hks1
      let t₀ : D₂ := ⟨0, FractionalIdeal.zero_mem _⟩; let g₀ : D₂ → ℂ := fun t ↦ if t = t₀ then g q t₀ else 0; let g₁ : D₂ → ℂ := fun t ↦ H (q, t)
      have hg_split : g q = fun t ↦ g₀ t + g₁ t := funext fun t ↦ by
        by_cases ht : t = t₀
        · subst ht; simp [g₀, g₁, H, show (t₀.1 : F) = 0 from rfl]
        · have ht0 : t.1 ≠ 0 := fun h0 ↦ ht (Subtype.ext h0)
          simp [g₀, g₁, H, ht, hq, ht0]
      have htsum_split : ∑' t : D₂, g q t = g q t₀ + ∑' t : D₂, H (q, t) := by
        conv_lhs => rw [hg_split]
        rw [(hasSum_ite_eq t₀ (g q t₀)).summable.tsum_add (hH_t q), tsum_ite_eq]
      have hg0 : g q t₀ = Z₀ * ∏ w : InfinitePlace F, (realEmb w (Quotient.out q) : ℂ) ^ (-k) * ((|realEmb w (Quotient.out q)| ^ (2 : ℕ) : ℝ) : ℂ) ^ (-(s - 1 / 2)) := by
        have hxi : ∀ w : InfinitePlace F, xiContinued k s (realEmb w (Quotient.out q) * (z w).im) (realEmb w t₀.1) =
            xiZeroCont k s (z w).im * ((realEmb w (Quotient.out q) : ℂ) ^ (-k) * ((|realEmb w (Quotient.out q)| ^ (2 : ℕ) : ℝ) : ℂ) ^ (-(s - 1 / 2))) := fun w ↦ by
          simpa [t₀] using xiContinued_zero_factor k hs0 (z w).im_pos ((map_ne_zero _).mpr hu)
        simp only [g, archFourierCont, t₀, zero_mul, map_zero, Complex.ofReal_zero, Finset.sum_const_zero, mul_zero, Rat.cast_zero, Complex.exp_zero, mul_one]
        rw [Finset.prod_congr rfl fun w _ ↦ by simpa [t₀] using hxi w, Finset.prod_mul_distrib]; refine congrArg (Z₀ * ·) (Finset.prod_congr rfl fun w _ ↦ ?_)
        rw [← Complex.ofReal_pow, sq_abs, zpow_neg, show -(s - 1 / 2) = 2⁻¹ - s by ring]
      simp only [hq, ↓reduceIte, hpo, orbTerm]
      change c₀ * ∑' t : D₂, archFourierCoeff k s (Quotient.out q) t.1 z * Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F (t.1 * v₀) : ℚ) : ℂ)) = _
      simp_rw [harch]; change c₀ * ∑' t : D₂, g q t = _; rw [htsum_split, hg0, mul_add]; ring
    · have hH0 : ∑' t : D₂, H (q, t) = 0 := by rw [tsum_congr fun t ↦ show H (q, t) = 0 from ite_eq_right fun h ↦ hq h.1, tsum_zero]
      simp [hq, orbTerm, hH0]
  rw [hzero, tsum_congr hinner, horb_sum.tsum_add hnon_sum, tsum_mul_left, tsum_mul_left]
  have hnon_eq : c₀ * ∑' q : Q, ∑' t : D₂, H (q, t) = partialEisNonconstCont k U L₁ L₂ u₀ v₀ z s := by
    dsimp only [partialEisNonconstCont]; congr 1; refine tsum_congr fun q ↦ ?_
    by_cases hq : P q
    · simp only [H, hq, true_and]; split_ifs with h1
      · refine tsum_congr fun t ↦ ?_; by_cases ht : t.1 = 0 <;> simp [ht, g]
      · exact absurd hq h1
    · split_ifs with h1
      · exact absurd h1 hq
      · rw [tsum_congr fun t ↦ show H (q, t) = 0 from ite_eq_right fun h ↦ hq h.1, tsum_zero]
  rw [hnon_eq]; change _ + (c₀ * Z₀ * orbitZetaSum k U L₁ u₀ (s - 1 / 2) + _) = _; ring

end Lib.HilbertModularForms
