module

public import Lib.HilbertModularForms.Geometry.Engine.ComplexAnalyticCuspBridge
public import Lib.HilbertModularForms.Silliman.IntegralConstTerm.Contracts
public import Lib.HilbertModularForms.Silliman.Rationality.N3GalLReciprocity
import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.DiamondHodgeLinComplex
import Lib.HilbertModularForms.Silliman.CuspHelper
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.NumberTheory.NumberField.Global.Approximation.Strong
import TauCeti.RingTheory.Coherent.Basic

/-!
# Adelic Squarefree Cusp Invariance Under Prime-to-`p` `diag(1, u)`

1. `cusp_dichotomy_of_sqf`: under `hsqf : ∀ v, ¬ (p : 𝓞 F) ∈ v.asIdeal →
   (narrowRayModulus 𝔫).exponent v ≤ 1`, every adelic cusp at `v ∣ 𝔫` (`v ∤ p`) lies in either
   `C_∞(v, 𝔫)` (`[1:0]`) or `C_0(v, 𝔫)` (`[0:1]`).
2. `scalarGL_approx_decomp`: decomposes `scalarGL u` (for any `u ∈ integralUnits (𝓞 F) F` trivial
   at all `v ∣ p`) as `scalarGL (unitEmbedding α) * scalarGL (primeToIdele 𝔫 𝔞⁻¹) * k` with
   `α ≫ 0`, `classMap (rayClassMk _ 𝔞) = 1` in `NarrowRayClassGroup (pPartIdeal p 𝔫)`, and
   `k ∈ K1 𝔫`.
3. `rightTranslate_diagGL_one_eq_self_of_pTrivial` & `constTermMap_mul_diagGL_one_of_pTrivial`:
   for `f ∈ ModularFormsChar k 𝔫 (ψ₀.comp classMap)` and `u ∈ integralUnits (𝓞 F) F` trivial at
   all `v ∣ p`, `rightTranslate (diagGL 1 u) f = f` and
   `constTermMap P p k 𝔫 f (g * diagGL 1 u) = constTermMap P p k 𝔫 f g` on all of `GL₂(𝔸ᶠ)`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.IntegralConstTerm
  Lib.HilbertModularForms.Silliman.Rationality
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut

section SqfDichotomy

variable {F : Type} [Field F] [NumberField F]

/-- Under `hsqf`, every matrix `g : GL₂(𝔸ᶠ)` at a prime-to-`p` divisor `v ∣ 𝔫` satisfies
either `cuspInftyPred (primeIdeal0 v) 𝔫 g` or `cuspZeroPred (primeIdeal0 v) 𝔫 g`. -/
theorem cusp_dichotomy_of_sqf {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    (hsqf : ∀ v : HeightOneSpectrum (𝓞 F), ¬ (p : 𝓞 F) ∈ v.asIdeal →
      (narrowRayModulus 𝔫).exponent v ≤ 1)
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) {v : HeightOneSpectrum (𝓞 F)}
    (hvp : ¬ (p : 𝓞 F) ∈ v.asIdeal) (hv𝔫 : v.asIdeal ∣ 𝔫.1) :
    mkAdelicCusp 𝔫 g ∈ CInftySet (primeIdeal0 v) 𝔫 ∨
      mkAdelicCusp 𝔫 g ∈ C0Set (primeIdeal0 v) 𝔫 := by
  by_cases hle : Valued.v (invCol g 0 v) ≤ Valued.v (invCol g 1 v)
  · refine Or.inr fun w hwv _ ↦ ?_
    have hw_dvd : w.asIdeal ∣ v.asIdeal := by simpa [primeIdeal0] using hwv
    have heq : w = v := HeightOneSpectrum.ext
      (v.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.le_of_dvd hw_dvd)).symm
    exact heq ▸ hle
  · refine Or.inl fun w ↦ ?_
    by_cases hwv : w = v
    · subst hwv
      have hlt : Valued.v (invCol g 1 w) < Valued.v (invCol g 0 w) := lt_of_not_ge hle
      have hx0 : invCol g 0 w ≠ 0 := fun h0 ↦ by
        rw [h0, map_zero] at hlt
        exact not_lt_of_ge zero_le hlt
      have hexp1 : min ((narrowRayModulus (primeIdeal0 w)).exponent w)
          ((narrowRayModulus 𝔫).exponent w) = 1 := by
        have hp_le : (narrowRayModulus (primeIdeal0 w)).exponent w = 1 := by
          simp [narrowRayModulus_exponent_primeIdeal0]
        have hn_pos : 0 < (narrowRayModulus 𝔫).exponent w :=
          Modulus.exponent_pos_of_mem_support ((Modulus.mem_support_iff _ w).mpr hv𝔫)
        have hn_le : (narrowRayModulus 𝔫).exponent w ≤ 1 := hsqf w hvp
        omega
      rw [hexp1, Nat.cast_one, max_eq_left hlt.le]
      by_cases h1 : invCol g 1 w = 0
      · simp [h1]
      · have hlog_lt : WithZero.log (Valued.v (invCol g 1 w)) <
            WithZero.log (Valued.v (invCol g 0 w)) := by
          rw [← WithZero.exp_lt_exp, WithZero.exp_log ((Valued.v).zero_iff.not.mpr h1),
            WithZero.exp_log ((Valued.v).zero_iff.not.mpr hx0)]
          exact hlt
        rw [← WithZero.exp_log ((Valued.v).zero_iff.not.mpr h1),
          ← WithZero.exp_log ((Valued.v).zero_iff.not.mpr hx0),
          ← WithZero.exp_add, WithZero.exp_le_exp]
        omega
    · simp [narrowRayModulus_exponent_primeIdeal0, hwv]

end SqfDichotomy

section DiagGLOneAction

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
private lemma exists_place_notMem (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∃ v₀ : HeightOneSpectrum (𝓞 F), v₀ ∉ S := by
  classical
  let N : ℕ := ∏ v ∈ S, Ideal.absNorm v.asIdeal
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (N + 1)
  have hq_ndvd : ¬ q ∣ N := fun h ↦ by
    have hNpos : 0 < N := Finset.prod_pos fun v _ ↦
      Ideal.absNorm_pos_of_nonZeroDivisors ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩
    have := Nat.le_of_dvd hNpos h
    omega
  have hq_norm : Algebra.norm ℤ (q : 𝓞 F) = (q : ℤ) ^ Module.finrank ℚ F := by
    apply Int.cast_injective (α := ℚ)
    rw [Algebra.coe_norm_int, show ((q : 𝓞 F) : F) = algebraMap ℚ F (q : ℚ) by simp,
      Algebra.norm_algebraMap]
    push_cast; simp
  have hne_top : Ideal.span {(q : 𝓞 F)} ≠ ⊤ := by
    rw [Ne, Ideal.eq_top_iff_one, Ideal.mem_span_singleton]
    rintro ⟨a, ha⟩
    have hnorm := congrArg (fun x : 𝓞 F ↦ Algebra.norm ℤ x) ha
    rw [map_mul, map_one, hq_norm] at hnorm
    have hqdvd : (q : ℤ) ∣ 1 := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Module.finrank_pos (R := ℚ) (M := F)).ne'
      rw [hk, pow_succ] at hnorm
      exact ⟨(q : ℤ) ^ k * Algebra.norm ℤ a, by linarith⟩
    exact hq_prime.not_dvd_one (Int.natCast_dvd_natCast.mp hqdvd)
  obtain ⟨m, hm_max, hqm⟩ := Ideal.exists_le_maximal _ hne_top
  have hm_ne_bot : m ≠ ⊥ := fun hbot ↦ by
    have hle : (q : 𝓞 F) ∈ (⊥ : Ideal (𝓞 F)) := hbot ▸ hqm (Ideal.subset_span (Set.mem_singleton _))
    rw [Ideal.mem_bot, Nat.cast_eq_zero] at hle
    exact hq_prime.ne_zero hle
  let v₀ : HeightOneSpectrum (𝓞 F) := ⟨m, hm_max.isPrime, hm_ne_bot⟩
  refine ⟨v₀, fun hvS ↦ hq_ndvd ?_⟩
  have hq_mem : (q : 𝓞 F) ∈ v₀.asIdeal := hqm (Ideal.subset_span (Set.mem_singleton _))
  have hq_dvd_norm : q ∣ Ideal.absNorm v₀.asIdeal := by
    have hdvd := Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hq_mem))
    rw [Ideal.absNorm_span_singleton, hq_norm, Int.natAbs_pow, Int.natAbs_natCast] at hdvd
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hq_prime).mp hdvd
    have hk0 : k ≠ 0 := fun h0 ↦
      (Ideal.absNorm_eq_one_iff.not.mpr v₀.isPrime.ne_top) (by simpa [h0] using hk)
    exact hk ▸ dvd_pow_self q hk0
  exact hq_dvd_norm.trans (Finset.dvd_prod_of_mem _ hvS)

private lemma scalarGL_approx_decomp (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    {u : 𝔸ᶠ[𝓞 F, F]ˣ} (hu : u ∈ integralUnits (𝓞 F) F)
    (hu_p : ∀ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ v.asIdeal →
      (u : 𝔸ᶠ[𝓞 F, F]) v = 1) :
    ∃ (α : Fˣ) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (k : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]),
      NumberField.IsTotallyPositive (α : F) ∧
      k ∈ K1 𝔫 ∧
      classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫) (rayClassMk (narrowRayModulus 𝔫) 𝔞) = 1 ∧
      scalarGL u = scalarGL (unitEmbedding (𝓞 F) F α) * scalarGL (primeToIdele 𝔫 𝔞⁻¹) * k := by
  classical
  let S := (narrowRayModulus 𝔫).support
  obtain ⟨v₀, hv₀S⟩ := exists_place_notMem S
  let r_v (v : HeightOneSpectrum (𝓞 F)) : ℝ :=
    ((WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero v)
      (WithZero.exp (-(((narrowRayModulus 𝔫).exponent v : ℤ)))) : NNReal) : ℝ)
  have hr_pos (v : HeightOneSpectrum (𝓞 F)) : 0 < r_v v :=
    NNReal.coe_pos.mpr (WithZeroMulInt.toNNReal_pos _ WithZero.exp_ne_zero)
  obtain ⟨x, hxS, hxT, -⟩ := exists_forall_algebraMap_mem_and_forall_norm_le_one (Sum.inl v₀) S
    Finset.univ
    (fun v hv h ↦ hv₀S (by injection h with h'; exact h' ▸ hv))
    (fun _ _ h ↦ by cases h)
    (fun v ↦ Metric.ball ((u : 𝔸ᶠ[𝓞 F, F]) v) (r_v v))
    (fun w ↦ Metric.ball (algebraMap F w.Completion 1) (1 / 2 : ℝ))
    (fun v _ ↦ ⟨Metric.isOpen_ball, ⟨(u : 𝔸ᶠ[𝓞 F, F]) v, Metric.mem_ball_self (hr_pos v)⟩⟩)
    (fun w _ ↦ ⟨Metric.isOpen_ball, ⟨algebraMap F w.Completion 1, Metric.mem_ball_self (by norm_num)⟩⟩)
  have hxpos : NumberField.IsTotallyPositive x := by
    rw [NumberField.isTotallyPositive_iff]
    intro w hw
    have hb := Metric.mem_ball.mp (hxT w (Finset.mem_univ w))
    rw [dist_eq_norm, ← map_sub] at hb
    have hnorm : |InfinitePlace.embedding_of_isReal hw (x - 1)| =
        ‖algebraMap F w.Completion (x - 1)‖ := by
      have hiso := (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hw).norm_map_of_map_zero
        (map_zero _) (algebraMap F w.Completion (x - 1))
      simpa [Real.norm_eq_abs] using hiso
    rw [← hnorm, map_sub, map_one, abs_lt] at hb
    linarith
  have hx0 : x ≠ 0 := fun h ↦ by
    have := NumberField.isTotallyPositive_iff.mp hxpos (Classical.arbitrary _) (IsTotallyReal.isReal _)
    simp [h] at this
  let α : Fˣ := Units.mk0 x hx0
  have hx_bound : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔫.1 →
      Valued.v (algebraMap F (v.adicCompletion F) (α : F) - (u : 𝔸ᶠ[𝓞 F, F]) v) <
        WithZero.exp (-((narrowRayModulus 𝔫).exponent v : ℤ)) := fun v hv ↦ by
    have hb := Metric.mem_ball.mp (hxS v ((Modulus.mem_support_iff _ v).mpr hv))
    rw [dist_eq_norm, NumberField.FinitePlace.norm_def] at hb
    exact (WithZeroMulInt.toNNReal_strictMono
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).lt_iff_lt.mp (NNReal.coe_lt_coe.mp hb)
  have huv_val (v : HeightOneSpectrum (𝓞 F)) : Valued.v ((u : 𝔸ᶠ[𝓞 F, F]) v) = 1 := by
    obtain ⟨hu_m, hu_i⟩ := mem_integralUnits_iff_val_mem_and_inv_mem.mp hu
    have hu1 : Valued.v ((u : 𝔸ᶠ[𝓞 F, F]) v) ≤ 1 :=
      (HeightOneSpectrum.mem_adicCompletionIntegers _ _ v).mp (mem_integralAdeles.mp hu_m v)
    have hui1 : Valued.v (((u⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v) ≤ 1 :=
      (HeightOneSpectrum.mem_adicCompletionIntegers _ _ v).mp (mem_integralAdeles.mp hu_i v)
    have hprod : Valued.v ((u : 𝔸ᶠ[𝓞 F, F]) v) * Valued.v (((u⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v) = 1 := by
      rw [← map_mul, ← FiniteAdeleRing.mul_apply, ← Units.val_mul, mul_inv_cancel]; simp
    exact le_antisymm hu1 (by rw [← hprod]; exact mul_le_mul' le_rfl hui1 |>.trans_eq (mul_one _))
  have hx_val1 : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔫.1 →
      v.valuation F (α : F) = 1 := fun v hv ↦ by
    have hexp : WithZero.exp (-((narrowRayModulus 𝔫).exponent v : ℤ)) < 1 := by
      have hpos : 0 < (narrowRayModulus 𝔫).exponent v :=
        Modulus.exponent_pos_of_mem_support ((Modulus.mem_support_iff _ v).mpr hv)
      rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by omega)
    have hlt := (hx_bound v hv).trans hexp
    rw [← huv_val v] at hlt
    have hadd := (Valued.v).map_add_of_distinct_val hlt.ne
    rw [sub_add_cancel, max_eq_right hlt.le, huv_val v] at hadd
    rwa [← v.valuedAdicCompletion_eq_valuation' (α : F)]
  have hα_pt : α ∈ primeToSubgroup (narrowRayModulus 𝔫) := mem_primeToSubgroup.mpr hx_val1
  let 𝔞 : idealsPrimeTo (narrowRayModulus 𝔫) :=
    TauCeti.NumberFieldArithmetic.principalIdealAway F (narrowRayModulus 𝔫).support ⟨α, hα_pt⟩
  have h𝔞_eq : (𝔞 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) = toPrincipalIdeal (𝓞 F) F α :=
    TauCeti.NumberFieldArithmetic.coe_principalIdealAway (narrowRayModulus 𝔫).support ⟨α, hα_pt⟩
  let α_u := unitEmbedding (𝓞 F) F α
  let w : 𝔸ᶠ[𝓞 F, F]ˣ := α_u⁻¹ * u
  let y : 𝔸ᶠ[𝓞 F, F]ˣ := primeToIdele 𝔫 𝔞⁻¹
  have hw_id : toFractionalIdeal w = (𝔞⁻¹ : idealsPrimeTo (narrowRayModulus 𝔫)) := by
    rw [map_mul, map_inv, toFractionalIdeal_unitEmbedding,
      (ker_toFractionalIdeal (R := 𝓞 F) (K := F)).ge hu, mul_one]
    ext1; rw [Units.val_inv_eq_inv_val, Subgroup.coe_inv, Units.val_inv_eq_inv_val, h𝔞_eq,
      coe_toPrincipalIdeal]
  have hy_id : toFractionalIdeal y = (𝔞⁻¹ : idealsPrimeTo (narrowRayModulus 𝔫)) :=
    toFractionalIdeal_primeToIdele 𝔫 𝔞⁻¹
  have hunit_yw : y⁻¹ * w ∈ integralUnits (𝓞 F) F := by
    rw [← ker_toFractionalIdeal, MonoidHom.mem_ker, map_mul, map_inv, hy_id, hw_id, inv_mul_cancel]
  have hmem_yw : (⟨((y⁻¹ * w : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]),
      (mem_integralUnits_iff_val_mem_and_inv_mem.mp hunit_yw).1⟩ - 1 :
      integralAdeles (𝓞 F) F) ∈ completedIdeal F 𝔫.1 := by
    have h𝔫0 : 𝔫.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2
    rw [← coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal h𝔫0]
    obtain ⟨t, ht⟩ := toFractionalIdeal_surjective (FractionalIdeal.mk0 F 𝔫)
    rw [mem_finiteAdelicIdeal_iff t ht, mem_integralAdeles]
    intro v; rw [FiniteAdeleRing.mul_apply]
    by_cases hv : v.asIdeal ∣ 𝔫.1
    · have hsub : (((y⁻¹ * w : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v) - 1 =
          -((algebraMap F (v.adicCompletion F) (α : F))⁻¹ *
            (algebraMap F (v.adicCompletion F) (α : F) - (u : 𝔸ᶠ[𝓞 F, F]) v)) := by
        rw [Units.val_mul, FiniteAdeleRing.mul_apply, coe_units_inv_apply,
          primeToIdele_apply_eq_one 𝔫 𝔞⁻¹ hv, inv_one, one_mul, Units.val_mul,
          FiniteAdeleRing.mul_apply, coe_units_inv_apply]
        have hne : algebraMap F (v.adicCompletion F) (α : F) ≠ 0 := by
          rw [Ne, map_eq_zero]; exact α.ne_zero
        change ((algebraMap F (v.adicCompletion F) (α : F))⁻¹ * (u : 𝔸ᶠ[𝓞 F, F]) v) - 1 = _
        field_simp [hne]; ring
      have hαv_val : Valued.v (algebraMap F (v.adicCompletion F) (α : F)) = 1 :=
        (v.valuedAdicCompletion_eq_valuation' (α : F)).trans (hx_val1 v hv)
      have ht_val : Valued.v (((t⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v) =
          WithZero.exp ((narrowRayModulus 𝔫).exponent v : ℤ) := by
        rw [valued_coe_units_inv_apply]
        have hord : adicOrd t v = ((narrowRayModulus 𝔫).exponent v : ℤ) := by
          rw [← count_coe_toFractionalIdeal t v, ht, FractionalIdeal.coe_mk0,
            FractionalIdeal.count_coeIdeal F v (nonZeroDivisors.ne_zero 𝔫.2),
            Modulus.exponent_def, narrowRayModulus_finitePart]
        rw [adicOrd_def] at hord
        have hv0 : Valued.v ((t : 𝔸ᶠ[𝓞 F, F]) v) ≠ 0 :=
          (Valued.v).zero_iff.not.mpr (coe_units_apply_ne_zero t v)
        rw [← WithZero.exp_log hv0, ← WithZero.exp_neg, hord]
      rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_mul, ht_val]
      change WithZero.exp ((narrowRayModulus 𝔫).exponent v : ℤ) *
        Valued.v ((((y⁻¹ * w : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v) - 1) ≤ 1
      rw [hsub, Valuation.map_neg, map_mul, map_inv₀, hαv_val, inv_one, one_mul]
      exact (mul_le_mul' le_rfl (hx_bound v hv).le).trans_eq
        (by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero])
    · have hord : adicOrd t v = 0 := by
        rw [← count_coe_toFractionalIdeal t v, ht, FractionalIdeal.coe_mk0]
        exact (FractionalIdeal.count_coeIdeal_eq_zero_iff (nonZeroDivisors.ne_zero 𝔫.2)).mpr hv
      have htv : Valued.v (((t⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v) ≤ 1 := by
        rw [valued_coe_units_inv_apply, adicOrd_eq_zero_iff.mp hord, inv_one]
      exact mul_mem ((HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mpr htv)
        (mem_integralAdeles.mp (Subtype.prop _) v)
  have hmk1 : classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫)
      (rayClassMk (narrowRayModulus 𝔫) 𝔞) = 1 := by
    rw [classMap_rayClassMk]
    let 𝔪 := narrowRayModulus (pPartIdeal p 𝔫)
    set 𝔞₀ := TauCeti.NumberFieldArithmetic.idealsAwayInclusion F
      (Modulus.support_mono (narrowRayModulus_pPartIdeal_dvd p 𝔫)) 𝔞
    have hα_pt₀ : α ∈ primeToSubgroup 𝔪 := mem_primeToSubgroup.mpr fun v hv ↦
      hx_val1 v (hv.trans ((Modulus.dvd_iff.mp (narrowRayModulus_pPartIdeal_dvd p 𝔫)).1))
    have hcongr : IsCongrOne 𝔪 α := by
      rw [isCongrOne_iff]
      refine ⟨fun v hv ↦ ?_, fun w _ ↦ NumberField.isTotallyPositive_iff.mp hxpos w _⟩
      have hv𝔫 := hv.trans ((Modulus.dvd_iff.mp (narrowRayModulus_pPartIdeal_dvd p 𝔫)).1)
      have hpos_p : 0 < (narrowRayModulus (pPartIdeal p 𝔫)).exponent v :=
        Modulus.exponent_pos_of_mem_support ((Modulus.mem_support_iff _ v).mpr hv)
      have hvp_exp : (p : 𝓞 F) ∈ v.asIdeal ∧
          (narrowRayModulus (pPartIdeal p 𝔫)).exponent v = (narrowRayModulus 𝔫).exponent v := by
        rw [pPartIdeal, narrowRayModulus_exponent_prod_pow] at hpos_p ⊢
        split_ifs at hpos_p ⊢ with hv_f
        · exact ⟨(Finset.mem_filter.mp hv_f).2, rfl⟩
        · simp at hpos_p
      rw [← v.valuedAdicCompletion_eq_valuation' ((α : F) - 1)]
      change Valued.v (algebraMap F (v.adicCompletion F) ((α : F) - 1)) ≤ _
      rw [map_sub, map_one, ← hu_p v hvp_exp.1, hvp_exp.2]
      exact (hx_bound v hv𝔫).le
    have hmk : 𝔞₀ = TauCeti.NumberFieldArithmetic.principalIdealAway F 𝔪.support ⟨α, hα_pt₀⟩ :=
      Subtype.ext ((TauCeti.NumberFieldArithmetic.coe_idealsAwayInclusion _ 𝔞).trans
        (h𝔞_eq.trans (TauCeti.NumberFieldArithmetic.coe_principalIdealAway 𝔪.support ⟨α, hα_pt₀⟩).symm))
    change rayClassMk 𝔪 𝔞₀ = 1
    rw [hmk, ← principalRayClass_apply, ← residueSignRayClass_residueSignHom,
      (residueSignHom_eq_one_iff ⟨α, hα_pt₀⟩).mpr (mem_congruenceSubgroup.mpr hcongr), map_one]
  refine ⟨α, 𝔞, scalarGL (y⁻¹ * w), hxpos,
    scalarGL_mem_K1_of_sub_one_mem 𝔫 hunit_yw hmem_yw, hmk1, ?_⟩
  rw [← map_mul, ← map_mul]; congr 1; dsimp only [α_u, w, y]; group

private lemma diamond_inv_eq_self_of_classMap_one {p : ℕ} {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {ψ₀ : NarrowRayClassGroup (pPartIdeal p 𝔫) →* ℂˣ} {f : AdelicFn F}
    (hf : f ∈ ModularFormsChar k 𝔫 (ψ₀.comp (classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫))))
    {𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)}
    (hmk1 : classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫) (rayClassMk (narrowRayModulus 𝔫) 𝔞) = 1) :
    diamond 𝔫 𝔞⁻¹ f = f := by
  have hdia := (Submodule.mem_iInf _).1 hf.2 𝔞⁻¹
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    sub_eq_zero] at hdia
  simp only [hdia, MonoidHom.comp_apply, map_inv, hmk1, inv_one, map_one, Units.val_one, one_smul]

/-- For `f ∈ ModularFormsChar k 𝔫 (ψ₀ ∘ classMap)` and ANY `u ∈ integralUnits (𝓞 F) F` with
`u_v = 1` at all `v ∣ p`, `rightTranslate (diagGL 1 u) f = f`. -/
theorem rightTranslate_diagGL_one_eq_self_of_pTrivial {p : ℕ} {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    (ψ₀ : NarrowRayClassGroup (pPartIdeal p 𝔫) →* ℂˣ) {f : AdelicFn F}
    (hf : f ∈ ModularFormsChar k 𝔫 (ψ₀.comp (classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫))))
    {u : 𝔸ᶠ[𝓞 F, F]ˣ} (hu : u ∈ integralUnits (𝓞 F) F)
    (hu_p : ∀ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ v.asIdeal →
      (u : 𝔸ᶠ[𝓞 F, F]) v = 1) :
    rightTranslate (diagGL (F := F) 1 u) f = f := by
  rw [rightTranslate_diagGL_one_eq_scalar k 𝔫 hu hf.1]
  obtain ⟨α, 𝔞, k₁, hα, hk₁, hmk1, hfac⟩ := scalarGL_approx_decomp p 𝔫 hu hu_p
  let s : GL (Fin 2) F := Matrix.GeneralLinearGroup.scalar (Fin 2) α
  have hs_pos : s ∈ GL2Plus F := by
    rw [mem_GL2Plus_iff, show (s.det : F) = (α : F) ^ 2 by
      simp [s, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin],
      NumberField.isTotallyPositive_iff]
    intro w _; simp [sq]
  have hs_eq : diagEmb s = scalarGL (unitEmbedding (𝓞 F) F α) := by
    apply Units.ext; apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [diagEmb, s, scalarGL, unitEmbedding]
  have hcomm : ∀ g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F],
      g * scalarGL (unitEmbedding (𝓞 F) F α) = scalarGL (unitEmbedding (𝓞 F) F α) * g := fun g ↦ by
    apply Units.ext; apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [scalarGL, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  have hs_inv : rightTranslate (scalarGL (unitEmbedding (𝓞 F) F α)) f = f := by
    ext z g
    have hslash := congrFun (mem_automorphicSubmodule_iff.mp hf.1.1.1.1 s hs_pos g) z
    rw [slash_scalar_totPos k α hα] at hslash
    simpa [rightTranslate, hs_eq, hcomm] using hslash
  have hdia_f := diamond_inv_eq_self_of_classMap_one hf hmk1
  ext z g
  change f z (g * scalarGL u) = f z g
  rw [hfac, ← mul_assoc, ← mul_assoc, mem_invariantSubmodule_iff.mp hf.1.1.1.2 _ hk₁]
  have hdia_apply := congr_fun (congr_fun hdia_f z) (g * scalarGL (unitEmbedding (𝓞 F) F α))
  change f z (g * scalarGL (unitEmbedding (𝓞 F) F α) * scalarGL (primeToIdele 𝔫 𝔞⁻¹)) = _
    at hdia_apply
  rw [hdia_apply]
  exact congr_fun (congr_fun hs_inv z) g

/-- For `f ∈ ModularFormsChar k 𝔫 (ψ₀ ∘ classMap)` and `u ∈ integralUnits (𝓞 F) F` trivial at
all `v ∣ p`, `constTermMap P p k 𝔫 f (g * diagGL 1 u) = constTermMap P p k 𝔫 f g` on all of
`GL₂(𝔸ᶠ)` (in particular at every cusp in `CuspPUnram p 𝔫`). -/
theorem constTermMap_mul_diagGL_one_of_pTrivial (P : PolarizationData F) (p : ℕ) {k : ℤ}
    {𝔫 : (Ideal (𝓞 F))⁰} (ψ₀ : NarrowRayClassGroup (pPartIdeal p 𝔫) →* ℂˣ) {f : AdelicFn F}
    (hf : f ∈ ModularFormsChar k 𝔫 (ψ₀.comp (classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫))))
    {u : 𝔸ᶠ[𝓞 F, F]ˣ} (hu : u ∈ integralUnits (𝓞 F) F)
    (hu_p : ∀ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ v.asIdeal →
      (u : 𝔸ᶠ[𝓞 F, F]) v = 1) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    constTermMap P p k 𝔫 f (g * diagGL (F := F) 1 u) = constTermMap P p k 𝔫 f g := by
  have hfac : diagGL (F := F) 1 u = scalarGL (F := F) u * diagGL (F := F) u⁻¹ 1 := by
    apply Units.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [diagGL, scalarGL, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hfac, ← mul_assoc, (constTermMap_mem_C_pkSpace P p hf.1).2.1 _ _
    (diagGL_mem_K1_of_mem_integralUnits 𝔫 ((integralUnits (𝓞 F) F).inv_mem hu))]
  obtain ⟨α, 𝔞, k₁, hα, hk₁, hmk1, hscal⟩ := scalarGL_approx_decomp p 𝔫 hu hu_p
  let b : GL (Fin 2) F := Matrix.GeneralLinearGroup.scalar (Fin 2) α
  have hb_borel : b ∈ BorelPlus F := ⟨by
    rw [mem_GL2Plus_iff, show (b.det : F) = (α : F) ^ 2 by
      simp [b, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin],
      NumberField.isTotallyPositive_iff]
    intro w' _; simp [sq], by simp [b]⟩
  have hb_eq : g * scalarGL (unitEmbedding (𝓞 F) F α) = diagEmb b * g := by
    have hs : diagEmb b = scalarGL (unitEmbedding (𝓞 F) F α) := by
      apply Units.ext; apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;> simp [diagEmb, b, scalarGL, unitEmbedding]
    rw [hs]; apply Units.ext; apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [scalarGL, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  have hsign : borelSign k ℂ b = 1 := by
    have hnorm_pos := NumberField.norm_pos_of_isTotallyPositive α.ne_zero hα
    unfold borelSign
    split_ifs with h1
    · rfl
    · exact absurd (Or.inr (by simpa [b] using hnorm_pos)) h1
  rw [hscal, ← mul_assoc, ← mul_assoc, (constTermMap_mem_C_pkSpace P p hf.1).2.1 _ _ hk₁,
    show g * scalarGL (unitEmbedding (𝓞 F) F α) * scalarGL (primeToIdele 𝔫 𝔞⁻¹) =
      diagEmb b * (g * scalarGL (primeToIdele 𝔫 𝔞⁻¹)) by rw [hb_eq, mul_assoc],
    (constTermMap_mem_C_pkSpace P p hf.1).2.2 _ _ hb_borel, hsign, one_mul]
  change diamondCusp 𝔫 𝔞⁻¹ ℂ (constTermMap P p k 𝔫 f) g = constTermMap P p k 𝔫 f g
  rw [← constTermMap_diamond P p 𝔞⁻¹ hf.1, diamond_inv_eq_self_of_classMap_one hf hmk1]

end DiagGLOneAction

end Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut
