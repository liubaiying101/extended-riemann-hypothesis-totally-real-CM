module

public import Lib.HilbertModularForms.Silliman.DegreeOne.ModPCuspSepPSOne
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import TauCeti.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar

/-!
# Ring-Theoretic Helpers for Mod-`𝔭` Completion Cusp Separation (`g = 1`)

Provides:
1. `moduleFinite_powerSeries_expand`: `R⟦X⟧` is module-finite over the image of `PowerSeries.expand N`.
2. `subst_jInvPSN_eq_expand`: `p.subst (jInvPSN R N) = (p.subst (jInvPSOne R)).expand N`.
3. `powerSeriesEvalCompleteRingHom`: evaluation `R⟦X⟧ →+* S` into an `I`-adically complete ring.
4. `eq_of_eq_on_of_adicCompletion`: uniqueness of maps out of `AdicCompletion I R` when `I.FG`.
5. `constantCoeff_subst_jInvPSN_sub`: `p.subst (jInvPSN R N) - partial ∈ (X ^ n)`.
-/

@[expose] public section

noncomputable section

open TauCeti

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section CompletionHelpers

theorem moduleFinite_powerSeries_expand (R : Type*) [CommRing R] (N : ℕ) [NeZero N] :
    Module.Finite (PowerSeries.expand (R := R) N (NeZero.ne N)).toRingHom.range (PowerSeries R) := by
  let A := (PowerSeries.expand (R := R) N (NeZero.ne N)).toRingHom.range
  let φ : (Fin N → A) →ₗ[A] PowerSeries R :=
    { toFun := fun u ↦ ∑ r : Fin N, (u r : PowerSeries R) * PowerSeries.X ^ r.1
      map_add' := fun u v ↦ by
        simp only [Pi.add_apply, Subring.coe_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, Subring.coe_mul, RingHom.id_apply,
          Algebra.smul_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        change (c : PowerSeries R) * (u r : PowerSeries R) * PowerSeries.X ^ r.1 =
          (c : PowerSeries R) * ((u r : PowerSeries R) * PowerSeries.X ^ r.1)
        ring }
  refine Module.Finite.of_surjective φ fun h ↦
    ⟨fun r ↦ ⟨PowerSeries.expand N (NeZero.ne N) (PowerSeries.mk fun k ↦ h.coeff (k * N + r.1)),
      _, rfl⟩, ?_⟩
  ext n
  change (PowerSeries.coeff n) (∑ r : Fin N, PowerSeries.expand N (NeZero.ne N)
      (PowerSeries.mk fun k ↦ h.coeff (k * N + r.1)) * PowerSeries.X ^ r.1) = h.coeff n
  rw [map_sum]
  have hterm : ∀ r : Fin N,
      (PowerSeries.coeff n) (PowerSeries.expand N (NeZero.ne N)
          (PowerSeries.mk fun k ↦ h.coeff (k * N + r.1)) * PowerSeries.X ^ r.1) =
        if r.1 = n % N then h.coeff n else 0 := fun r ↦ by
    rw [mul_comm, PowerSeries.coeff_X_pow_mul']
    have hmod_lt : n % N < N := Nat.mod_lt n (NeZero.pos N)
    have hmod_le : n % N ≤ n := Nat.mod_le n N
    have hdiv : N * (n / N) + n % N = n := Nat.div_add_mod n N
    have hrlt : r.1 < N := r.2
    by_cases hrem : r.1 = n % N
    · have hsub : n - n % N = (n / N) * N := by
        rw [mul_comm]; exact Nat.sub_eq_of_eq_add (by omega)
      have hdvd : N ∣ n - n % N := ⟨n / N, by rw [hsub, mul_comm]⟩
      simp only [hrem, ↓reduceIte, PowerSeries.coeff_expand]
      rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hmod_le hnot),
        ite_eq_left_iff.mpr (fun hnot ↦ absurd hdvd hnot),
        PowerSeries.coeff_mk, hsub, Nat.mul_div_cancel _ (NeZero.pos N), Nat.div_add_mod']
    · simp only [hrem, ↓reduceIte]
      split_ifs with hr
      · rw [PowerSeries.coeff_expand]
        split_ifs with hdvd
        · exfalso; apply hrem
          obtain ⟨q, hq⟩ := hdvd
          have hsum : N * q + r.1 = n := by omega
          have hmod_eq : (N * q + r.1) % N = r.1 := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
          rw [← hmod_eq, hsum]
        · rfl
      · rfl
  have hfin_eq : ∀ x : Fin N,
      ((x : ℕ) = n % N) ↔ x = ⟨n % N, Nat.mod_lt n (NeZero.pos N)⟩ :=
    fun x ↦ (Fin.ext_iff (a := x) (b := ⟨n % N, Nat.mod_lt n (NeZero.pos N)⟩)).symm
  simp_rw [hterm, hfin_eq]
  rw [Finset.sum_ite_eq' Finset.univ (⟨n % N, Nat.mod_lt n (NeZero.pos N)⟩ : Fin N)
    (fun _ ↦ h.coeff n)]
  simp only [Finset.mem_univ, ↓reduceIte]

private lemma powerSeries_eq_partial_add_tail (R : Type*) [CommRing R] (p : PowerSeries R)
    (n : ℕ) :
    p = (∑ k ∈ Finset.range n, PowerSeries.C (p.coeff k) * PowerSeries.X ^ k) +
      PowerSeries.X ^ n * PowerSeries.mk fun k ↦ p.coeff (k + n) := by
  ext k
  rw [map_add, map_sum (PowerSeries.coeff k)]
  by_cases hk : k < n
  · have hc : (PowerSeries.X ^ n * PowerSeries.mk fun j ↦ p.coeff (j + n)).coeff k = 0 := by
      rw [PowerSeries.coeff_X_pow_mul']
      simp only [show ¬ n ≤ k by omega, ↓reduceIte]
    rw [hc, add_zero]
    have hsum : ∀ i ∈ Finset.range n,
        (PowerSeries.C (p.coeff i) * PowerSeries.X ^ i).coeff k =
          if i = k then p.coeff k else 0 := fun i _ ↦ by
      rw [PowerSeries.coeff_C_mul_X_pow]
      by_cases h : k = i <;> simp [h, eq_comm]
    rw [Finset.sum_congr rfl hsum, Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · exact absurd (Finset.mem_range.mpr hk) h
  · have hsum : ∑ i ∈ Finset.range n,
        (PowerSeries.C (p.coeff i) * PowerSeries.X ^ i).coeff k = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [PowerSeries.coeff_C_mul_X_pow]
        split_ifs with h
        · rw [Finset.mem_range] at hi; omega
        · rfl
    have hle : n ≤ k := Nat.le_of_not_lt hk
    rw [hsum, zero_add, PowerSeries.coeff_X_pow_mul']
    split_ifs
    rw [PowerSeries.coeff_mk, Nat.sub_add_cancel hle]

theorem subst_jInvPSN_eq_expand (R : Type*) [CommRing R] (N : ℕ) [NeZero N]
    (p : PowerSeries R) :
    p.subst (jInvPSN R N) = PowerSeries.expand N (NeZero.ne N) (p.subst (jInvPSOne R)) := by
  have h1 : PowerSeries.HasSubst (jInvPSOne R) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (jInvPSOne_constantCoeff R)
  have hN : PowerSeries.HasSubst (jInvPSN R N) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (jInvPSN_constantCoeff R N)
  ext n
  let polyPart : PowerSeries R :=
    ∑ k ∈ Finset.range (n + 1), PowerSeries.C (p.coeff k) * PowerSeries.X ^ k
  let tail : PowerSeries R := PowerSeries.mk fun k ↦ p.coeff (k + (n + 1))
  have hp_eq : p = polyPart + PowerSeries.X ^ (n + 1) * tail :=
    powerSeries_eq_partial_add_tail R p (n + 1)
  let ψ1 : PowerSeries R →ₐ[R] PowerSeries R := PowerSeries.substAlgHom h1
  let ψN : PowerSeries R →ₐ[R] PowerSeries R := PowerSeries.substAlgHom hN
  have hpoly1 : ψ1 polyPart =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.C (p.coeff k) * (jInvPSOne R) ^ k := by
    dsimp only [polyPart]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hC : ψ1 (PowerSeries.C (p.coeff k)) = PowerSeries.C (p.coeff k) :=
      ψ1.commutes (p.coeff k)
    rw [map_mul, map_pow, PowerSeries.substAlgHom_X h1, hC]
  have hpolyN : ψN polyPart =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.C (p.coeff k) * (jInvPSN R N) ^ k := by
    dsimp only [polyPart]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hC : ψN (PowerSeries.C (p.coeff k)) = PowerSeries.C (p.coeff k) :=
      ψN.commutes (p.coeff k)
    rw [map_mul, map_pow, PowerSeries.substAlgHom_X hN, hC]
  have hpoly_exp : PowerSeries.expand N (NeZero.ne N) (ψ1 polyPart) = ψN polyPart := by
    rw [hpoly1, hpolyN, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_pow, PowerSeries.expand_C, jInvPSN_eq_expand]
  have hremN_coeff : (ψN (PowerSeries.X ^ (n + 1) * tail)).coeff n = 0 := by
    have hxpow : (jInvPSN R N) ^ (n + 1) =
        PowerSeries.X ^ (N * (n + 1)) *
          (((isUnit_expand_qMulJIntPS_map R N).unit⁻¹ : (PowerSeries R)ˣ).val ^ (n + 1)) := by
      dsimp only [jInvPSN]; rw [mul_pow, ← pow_mul]
    rw [map_mul, map_pow, PowerSeries.substAlgHom_X hN, hxpow, mul_assoc,
      PowerSeries.coeff_X_pow_mul']
    have hlt : n < N * (n + 1) := lt_of_lt_of_le (Nat.lt_succ_self n)
      (Nat.le_mul_of_pos_left (n + 1) (NeZero.pos N))
    simp [hlt.not_ge]
  have hrem1_coeff : (PowerSeries.expand N (NeZero.ne N)
      (ψ1 (PowerSeries.X ^ (n + 1) * tail))).coeff n = 0 := by
    have hxpow1 : (jInvPSOne R) ^ (n + 1) =
        PowerSeries.X ^ (n + 1) *
          (((isUnit_qMulJIntPS_map R).unit⁻¹ : (PowerSeries R)ˣ).val ^ (n + 1)) := by
      dsimp only [jInvPSOne]; rw [mul_pow]
    rw [map_mul, map_pow, PowerSeries.substAlgHom_X h1, hxpow1, mul_assoc, map_mul, map_pow,
      PowerSeries.expand_X, ← pow_mul, PowerSeries.coeff_X_pow_mul']
    have hlt : n < N * (n + 1) := lt_of_lt_of_le (Nat.lt_succ_self n)
      (Nat.le_mul_of_pos_left (n + 1) (NeZero.pos N))
    simp [hlt.not_ge]
  rw [hp_eq, ← PowerSeries.coe_substAlgHom hN, ← PowerSeries.coe_substAlgHom h1]
  change (PowerSeries.coeff n) (ψN (polyPart + PowerSeries.X ^ (n + 1) * tail)) =
    (PowerSeries.coeff n) (PowerSeries.expand N (NeZero.ne N)
      (ψ1 (polyPart + PowerSeries.X ^ (n + 1) * tail)))
  rw [map_add, map_add, map_add, map_add, map_add, hpoly_exp,
    hremN_coeff, hrem1_coeff]

def powerSeriesPartialSum {R S : Type*} [CommRing R] [CommRing S] (α : R →+* S) (x : S)
    (p : PowerSeries R) (n : ℕ) : S :=
  ∑ k ∈ Finset.range n, α (p.coeff k) * x ^ k

lemma powerSeriesPartialSum_cauchy {R S : Type*} [CommRing R] [CommRing S]
    (I : Ideal S) (α : R →+* S) (x : S) (hx : x ∈ I) (p : PowerSeries R) :
    ∀ {m n : ℕ}, m ≤ n →
      powerSeriesPartialSum α x p m ≡ powerSeriesPartialSum α x p n
        [SMOD (I ^ m • ⊤ : Submodule S S)] := by
  intro m n hmn
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← Ideal.neg_mem_iff, neg_sub]
  dsimp only [powerSeriesPartialSum]
  rw [← Finset.sum_range_add_sum_Ico _ hmn, add_sub_cancel_left]
  exact Ideal.sum_mem _ fun k hk ↦
    Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (Finset.mem_Ico.mp hk).1 (Ideal.pow_mem_pow hx k))

def powerSeriesEvalLimit {R S : Type*} [CommRing R] [CommRing S]
    (I : Ideal S) [IsPrecomplete I S] (α : R →+* S) (x : S) (hx : x ∈ I) (p : PowerSeries R) : S :=
  (IsPrecomplete.prec (inferInstance : IsPrecomplete I S)
    (f := powerSeriesPartialSum α x p)
    (fun {_ _} h ↦ powerSeriesPartialSum_cauchy I α x hx p h)).choose

lemma powerSeriesEvalLimit_sub_mem {R S : Type*} [CommRing R] [CommRing S]
    (I : Ideal S) [IsPrecomplete I S] (α : R →+* S) (x : S) (hx : x ∈ I)
    (p : PowerSeries R) (n : ℕ) :
    powerSeriesEvalLimit I α x hx p - powerSeriesPartialSum α x p n ∈ I ^ n := by
  have h := ((IsPrecomplete.prec (inferInstance : IsPrecomplete I S)
    (f := powerSeriesPartialSum α x p)
    (fun {_ _} h ↦ powerSeriesPartialSum_cauchy I α x hx p h)).choose_spec n).symm
  rwa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h

def powerSeriesEvalCompleteRingHom {R S : Type*} [CommRing R] [CommRing S]
    (I : Ideal S) [IsAdicComplete I S] (α : R →+* S) (x : S) (hx : x ∈ I) :
    PowerSeries R →+* S where
  toFun := powerSeriesEvalLimit I α x hx
  map_one' := by
    refine sub_eq_zero.mp <| IsHausdorff.haus (I := I) inferInstance (_ - 1) fun n ↦ ?_
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
    rcases n with _ | n
    · simp [pow_zero]
    · have h1 : powerSeriesPartialSum α x 1 (n + 1) = 1 := by
        rw [powerSeriesPartialSum, Finset.sum_range_succ']
        simp [Finset.sum_eq_zero, PowerSeries.coeff_one]
      simpa [h1] using powerSeriesEvalLimit_sub_mem I α x hx 1 (n + 1)
  map_zero' := by
    refine sub_eq_zero.mp <| IsHausdorff.haus (I := I) inferInstance (_ - 0) fun n ↦ ?_
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, sub_zero]
    have h0 : powerSeriesPartialSum α x 0 n = 0 := Finset.sum_eq_zero fun k _ ↦ by simp
    simpa [h0] using powerSeriesEvalLimit_sub_mem I α x hx 0 n
  map_add' p q := by
    refine sub_eq_zero.mp <| IsHausdorff.haus (I := I) inferInstance (_ - (_ + _)) fun n ↦ ?_
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
    have hsp := powerSeriesEvalLimit_sub_mem I α x hx (p + q) n
    have hp := powerSeriesEvalLimit_sub_mem I α x hx p n
    have hq := powerSeriesEvalLimit_sub_mem I α x hx q n
    have hsum : powerSeriesPartialSum α x (p + q) n =
        powerSeriesPartialSum α x p n + powerSeriesPartialSum α x q n := by
      simp only [powerSeriesPartialSum, map_add, add_mul, Finset.sum_add_distrib]
    have hdiff : powerSeriesEvalLimit I α x hx (p + q) -
          (powerSeriesEvalLimit I α x hx p + powerSeriesEvalLimit I α x hx q) =
        (powerSeriesEvalLimit I α x hx (p + q) - powerSeriesPartialSum α x (p + q) n) -
          (powerSeriesEvalLimit I α x hx p - powerSeriesPartialSum α x p n) -
          (powerSeriesEvalLimit I α x hx q - powerSeriesPartialSum α x q n) := by
      rw [hsum]; ring
    rw [hdiff]
    exact Ideal.sub_mem _ (Ideal.sub_mem _ hsp hp) hq
  map_mul' p q := by
    refine sub_eq_zero.mp <| IsHausdorff.haus (I := I) inferInstance (_ - _ * _) fun n ↦ ?_
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
    have hsp := powerSeriesEvalLimit_sub_mem I α x hx (p * q) n
    have hp := powerSeriesEvalLimit_sub_mem I α x hx p n
    have hq := powerSeriesEvalLimit_sub_mem I α x hx q n
    have hmul_mod : powerSeriesPartialSum α x (p * q) n -
        powerSeriesPartialSum α x p n * powerSeriesPartialSum α x q n ∈ I ^ n := by
      dsimp only [powerSeriesPartialSum]
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      have hsplit : ∑ ij ∈ Finset.range n ×ˢ Finset.range n,
          (α (p.coeff ij.1) * x ^ ij.1) * (α (q.coeff ij.2) * x ^ ij.2) =
          (∑ ij ∈ (Finset.range n ×ˢ Finset.range n).filter (fun ij ↦ ij.1 + ij.2 < n),
            α (p.coeff ij.1 * q.coeff ij.2) * x ^ (ij.1 + ij.2)) +
          (∑ ij ∈ (Finset.range n ×ˢ Finset.range n).filter (fun ij ↦ ¬ (ij.1 + ij.2 < n)),
            α (p.coeff ij.1 * q.coeff ij.2) * x ^ (ij.1 + ij.2)) := by
        rw [← Finset.sum_filter_add_sum_filter_not _ (fun ij : ℕ × ℕ ↦ ij.1 + ij.2 < n)]
        congr 1 <;> refine Finset.sum_congr rfl fun ij _ ↦ ?_ <;>
          rw [map_mul, pow_add] <;> ring
      have hlt_eq : ∑ ij ∈ (Finset.range n ×ˢ Finset.range n).filter (fun ij ↦ ij.1 + ij.2 < n),
          α (p.coeff ij.1 * q.coeff ij.2) * x ^ (ij.1 + ij.2) =
          ∑ k ∈ Finset.range n, α ((p * q).coeff k) * x ^ k := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun ij : ℕ × ℕ ↦ ij.1 + ij.2)
          (t := Finset.range n) (fun ij hij ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hij).2)]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [PowerSeries.coeff_mul, map_sum, Finset.sum_mul]
        refine Finset.sum_congr (by
          ext ⟨a, b⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          rw [Finset.HasAntidiagonal.mem_antidiagonal]
          have hk' : k < n := Finset.mem_range.mp hk
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨⟨by omega, by omega⟩, by omega⟩, h⟩⟩) fun ij hij ↦ ?_
        have hij' : ij.1 + ij.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
        rw [hij']
      rw [hsplit, hlt_eq, sub_add_cancel_left, Ideal.neg_mem_iff]
      exact Ideal.sum_mem _ fun ij hij ↦ Ideal.mul_mem_left _ _
        (Ideal.pow_le_pow_right (Nat.le_of_not_lt (Finset.mem_filter.mp hij).2)
          (Ideal.pow_mem_pow hx _))
    have hdiff : powerSeriesEvalLimit I α x hx (p * q) -
          powerSeriesEvalLimit I α x hx p * powerSeriesEvalLimit I α x hx q =
        (powerSeriesEvalLimit I α x hx (p * q) - powerSeriesPartialSum α x (p * q) n) +
          (powerSeriesPartialSum α x (p * q) n -
            powerSeriesPartialSum α x p n * powerSeriesPartialSum α x q n) -
          (powerSeriesEvalLimit I α x hx p - powerSeriesPartialSum α x p n) *
            powerSeriesEvalLimit I α x hx q -
          powerSeriesPartialSum α x p n *
            (powerSeriesEvalLimit I α x hx q - powerSeriesPartialSum α x q n) := by ring
    rw [hdiff]
    exact Ideal.sub_mem _ (Ideal.sub_mem _ (Ideal.add_mem _ hsp hmul_mod)
      (Ideal.mul_mem_right _ _ hp)) (Ideal.mul_mem_left _ _ hq)

theorem powerSeriesEvalCompleteRingHom_sub_partial_mem {R S : Type*} [CommRing R] [CommRing S]
    (I : Ideal S) [IsAdicComplete I S] (α : R →+* S) (x : S) (hx : x ∈ I)
    (p : PowerSeries R) (n : ℕ) :
    powerSeriesEvalCompleteRingHom I α x hx p -
        (∑ k ∈ Finset.range n, α (p.coeff k) * x ^ k) ∈ I ^ n :=
  powerSeriesEvalLimit_sub_mem I α x hx p n

theorem eq_of_eq_on_of_adicCompletion {R S : Type*} [CommRing R] [CommRing S]
    (I : Ideal R) (hfg : I.FG) (J : Ideal S) [IsHausdorff J S]
    (f₁ f₂ : AdicCompletion I R →+* S)
    (hof : ∀ r : R, f₁ (AdicCompletion.of I R r) = f₂ (AdicCompletion.of I R r))
    (hmap1 : (I.map (algebraMap R (AdicCompletion I R))).map f₁ ≤ J)
    (hmap2 : (I.map (algebraMap R (AdicCompletion I R))).map f₂ ≤ J) :
    f₁ = f₂ := by
  refine RingHom.ext fun x ↦ sub_eq_zero.mp <|
    IsHausdorff.haus (I := J) inferInstance (f₁ x - f₂ x) fun n ↦ ?_
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.evalₐ I n x)
  have hker : x - AdicCompletion.of I R r ∈ (I ^ n).map (algebraMap R (AdicCompletion I R)) := by
    rw [← AdicCompletion.ker_evalₐ_eq_map_pow hfg n, RingHom.mem_ker, map_sub]
    change AdicCompletion.evalₐ I n x - AdicCompletion.evalₐ I n (algebraMap R _ r) = 0
    rw [AlgHom.commutes, ← hr]
    exact sub_self _
  have hpow : (I ^ n).map (algebraMap R (AdicCompletion I R)) =
      (I.map (algebraMap R (AdicCompletion I R))) ^ n := Ideal.map_pow _ _ _
  rw [hpow] at hker
  have h1 : f₁ (x - AdicCompletion.of I R r) ∈ J ^ n :=
    Ideal.pow_right_mono hmap1 n (Ideal.map_pow f₁ _ n ▸ Ideal.mem_map_of_mem f₁ hker)
  have h2 : f₂ (x - AdicCompletion.of I R r) ∈ J ^ n :=
    Ideal.pow_right_mono hmap2 n (Ideal.map_pow f₂ _ n ▸ Ideal.mem_map_of_mem f₂ hker)
  rw [map_sub] at h1 h2
  have hdiff : f₁ x - f₂ x =
      (f₁ x - f₁ (AdicCompletion.of I R r)) - (f₂ x - f₂ (AdicCompletion.of I R r)) := by
    rw [hof r]; ring
  rw [hdiff]
  exact Ideal.sub_mem _ h1 h2

theorem constantCoeff_subst_jInvPSN_sub {R : Type*} [CommRing R] (N : ℕ) [NeZero N]
    (p : PowerSeries R) (n : ℕ) :
    p.subst (jInvPSN R N) -
        (∑ k ∈ Finset.range n, PowerSeries.C (p.coeff k) * (jInvPSN R N) ^ k) ∈
      Ideal.span {(PowerSeries.X : PowerSeries R) ^ n} := by
  have hN : PowerSeries.HasSubst (jInvPSN R N) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (jInvPSN_constantCoeff R N)
  let polyPart : PowerSeries R :=
    ∑ k ∈ Finset.range n, PowerSeries.C (p.coeff k) * PowerSeries.X ^ k
  let tail : PowerSeries R := PowerSeries.mk fun k ↦ p.coeff (k + n)
  have hp_eq : p = polyPart + PowerSeries.X ^ n * tail := powerSeries_eq_partial_add_tail R p n
  let ψN : PowerSeries R →ₐ[R] PowerSeries R := PowerSeries.substAlgHom hN
  have hpolyN : ψN polyPart =
      ∑ k ∈ Finset.range n, PowerSeries.C (p.coeff k) * (jInvPSN R N) ^ k := by
    dsimp only [polyPart]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hC : ψN (PowerSeries.C (p.coeff k)) = PowerSeries.C (p.coeff k) :=
      ψN.commutes (p.coeff k)
    rw [map_mul, map_pow, PowerSeries.substAlgHom_X hN, hC]
  have hxpow : (jInvPSN R N) ^ n =
      PowerSeries.X ^ (N * n) *
        (((isUnit_expand_qMulJIntPS_map R N).unit⁻¹ : (PowerSeries R)ˣ).val ^ n) := by
    dsimp only [jInvPSN]; rw [mul_pow, ← pow_mul]
  rw [show p.subst (jInvPSN R N) = ψN (polyPart + PowerSeries.X ^ n * tail) from by
    rw [← hp_eq, PowerSeries.coe_substAlgHom hN]]
  rw [map_add, hpolyN, add_sub_cancel_left, map_mul, map_pow, PowerSeries.substAlgHom_X hN, hxpow]
  have hle : n ≤ N * n := Nat.le_mul_of_pos_left n (NeZero.pos N)
  rw [show N * n = n + (N * n - n) by omega, pow_add, mul_assoc, mul_assoc]
  exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩

end CompletionHelpers

end Lib.HilbertModularForms.Silliman.DegreeOne
