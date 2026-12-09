module

public import Lib.HilbertModularForms.Silliman.Theta.DiamondModOne
public import Mathlib.GroupTheory.Sylow
import Lib.HilbertModularForms.Geometry.Engine.ComplexAnalyticCuspBridge
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Tactic.TypeStar
import TauCeti.NumberTheory.NumberField.Global.RayClass.Finite

/-!
# `fnPow` Congruences and `p`-Sylow Norm + Prime-to-`p` Index Average (`hasseLift_sylow_norm_p`)

Generalizes `Theta/SylowCongruence.lean` from `p = 2` to an arbitrary prime `p`:
proves `fnPow_p_pow_congruence`, `qExp_mulFnProd_one_mod_p`, and `hasseLift_sylow_norm_p`
(ZERO division by `p^{v_p(h^+)}`).
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman
open Lib.HilbertModularForms.Silliman.Theta
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ThetaGeneric

section SylowCongruence

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
private theorem fnPow_mul (f : AdelicFn F) (a : ℕ) : ∀ b : ℕ, fnPow f (a * b) = fnPow (fnPow f a) b
  | 0 => by simp [fnPow_zero]
  | b + 1 => by rw [Nat.mul_succ, fnPow_add, fnPow_mul f a b, fnPow_succ]

private theorem map_qExpPow {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (P : PolarizationData F) (x : QExpansion F A) :
    ∀ n : ℕ, QExpansion.map φ (qExpPow P x n) = qExpPow P (QExpansion.map φ x) n
  | 0 => by
    ext 𝔪
    · change (QExpansion.map φ (qExpOne A)).coeff 𝔪 = (qExpOne B).coeff 𝔪
      rw [QExpansion.map_coeff]; simp [qExpOne, QExpansion.coeff]
    · change (QExpansion.map φ (qExpOne A)).const 𝔪 = (qExpOne B).const 𝔪
      rw [QExpansion.map_const]; simp [qExpOne, QExpansion.const]
  | n + 1 => by rw [qExpPow, QExpansion.map_mul, map_qExpPow φ P x n, qExpPow]

private theorem qExpPow_const {A : Type*} [CommRing A] (P : PolarizationData F)
    (x : QExpansion F A) (cl : NarrowClassGroup F) :
    ∀ n : ℕ, (qExpPow P x n).const cl = (x.const cl) ^ n
  | 0 => by simp [qExpPow, qExpOne, QExpansion.const]
  | n + 1 => by
    change (qExpPow P x n).const cl * x.const cl = (x.const cl) ^ (n + 1)
    rw [qExpPow_const P x cl n, pow_succ]

/-- Iterated `p^M`-th power congruence: if `qExp P k₀ f` is integral with `coeff ≡ 0 (mod p)` and
`const = 1`, and `constTermMap = 1`, then `fnPow f (p ^ M * q)` has integral `qExp` with
`coeff ≡ 0 (mod p^(M+1))`, `const = 1`, and `constTermMap = 1`. -/
theorem fnPow_p_pow_congruence (P : PolarizationData F) (p : ℕ) {k₀ : ℤ}
    {f : AdelicFn F} (hf : f ∈ ModularForms k₀ (K1 1))
    {q₀ : QExpansion F ℤ} (hq₀ : QExpansion.map (Int.castRingHom ℂ) q₀ = qExp P k₀ f)
    (hcoeff : ∀ 𝔪, (p : ℤ) ∣ q₀.coeff 𝔪) (hconst : ∀ cl, q₀.const cl = 1)
    (hg : ∀ g, constTermMap P p k₀ 1 f g = 1) :
    ∀ (M q : ℕ), 0 < q →
      ∃ qF : QExpansion F ℤ,
        QExpansion.map (Int.castRingHom ℂ) qF = qExp P ((p ^ M * q : ℕ) * k₀) (fnPow f (p ^ M * q)) ∧
        (∀ 𝔪, (p : ℤ) ^ (M + 1) ∣ qF.coeff 𝔪) ∧
        (∀ cl, qF.const cl = 1) ∧
        (∀ g, constTermMap P p ((p ^ M * q : ℕ) * k₀) 1 (fnPow f (p ^ M * q)) g = 1) := by
  intro M
  induction M with
  | zero =>
    intro q hq
    induction q, hq using Nat.le_induction with
    | base =>
      refine ⟨q₀, by simpa [fnPow_one] using hq₀, fun 𝔪 ↦ by simpa using hcoeff 𝔪, hconst,
        by simpa [fnPow_one] using hg⟩
    | succ q hq ih =>
      obtain ⟨qPrev, hqPrev_eq, hqPrev_c, hqPrev_0, _⟩ := ih
      refine ⟨QExpansion.mul P qPrev q₀, ?_, ?_, ?_, ?_⟩
      · have hm := qExp_mulFn P (fnPow_mem_ModularForms hf (p ^ 0 * q)) hf
        rw [QExpansion.map_mul, hqPrev_eq, hq₀, ← hm]; congr 1; push_cast; ring
      · intro 𝔪
        simp only [QExpansion.mul, LinearMap.mk₂_apply, QExpansion.coeff]
        rw [hqPrev_0, hconst, one_mul, mul_one]
        exact dvd_add (dvd_add (by simp only [zero_add, pow_one]; exact hcoeff 𝔪) (hqPrev_c 𝔪))
          (Finset.dvd_sum fun _ _ ↦ dvd_mul_of_dvd_left (hqPrev_c _) _)
      · intro cl
        change qPrev.const cl * q₀.const cl = 1
        rw [hqPrev_0 cl, hconst cl, one_mul]
      · intro g
        rw [constTermMap_fnPow P p hf g, hg g, one_pow]
  | succ M ih =>
    intro q hq
    obtain ⟨qPrev, hqPrev_eq, hqPrev_c, hqPrev_0, _⟩ := ih q hq
    let qNext := qExpPow P qPrev p
    have hmod := qExpPow_p_one_mod P p (Nat.succ_le_succ (Nat.zero_le M)) hqPrev_c
      (fun cl ↦ by rw [hqPrev_0 cl, sub_self]; exact dvd_zero _)
    refine ⟨qNext, ?_, hmod.1, fun cl ↦ ?_, fun g ↦ ?_⟩
    · rw [show qNext = qExpPow P qPrev p from rfl, map_qExpPow, hqPrev_eq]
      have hpow_fn : fnPow f (p ^ (M + 1) * q) = fnPow (fnPow f (p ^ M * q)) p := by
        rw [show p ^ (M + 1) * q = (p ^ M * q) * p by rw [pow_succ]; ring, fnPow_mul]
      have hwt : ((p ^ (M + 1) * q : ℕ) : ℤ) * k₀ = (p : ℤ) * ((p ^ M * q : ℕ) * k₀) := by
        push_cast; ring
      rw [hpow_fn, hwt, qExp_fnPow P (fnPow_mem_ModularForms hf (p ^ M * q)) p]
    · rw [show qNext = qExpPow P qPrev p from rfl, qExpPow_const, hqPrev_0 cl, one_pow]
    · rw [constTermMap_fnPow P p hf g, hg g, one_pow]

/-- Product of `q`-expansions congruent to `1 (mod p^m)` is congruent to `1 (mod p^m)`. -/
theorem qExp_mulFnProd_one_mod_p {ι : Type*} [DecidableEq ι] (P : PolarizationData F)
    (p : ℕ) (s : Finset ι) (k : ℤ) (m : ℕ) (f : ι → AdelicFn F)
    (hf : ∀ i ∈ s, f i ∈ ModularForms k (K1 1))
    (hq : ∀ i ∈ s, ∃ qi : QExpansion F ℤ,
      QExpansion.map (Int.castRingHom ℂ) qi = qExp P k (f i) ∧
      (∀ 𝔪, (p : ℤ) ^ m ∣ qi.coeff 𝔪) ∧ (∀ cl, qi.const cl = 1)) :
    ∃ qS : QExpansion F ℤ,
      QExpansion.map (Int.castRingHom ℂ) qS = qExp P (s.card * k) (mulFnProd s f) ∧
      (∀ 𝔪, (p : ℤ) ^ m ∣ qS.coeff 𝔪) ∧ (∀ cl, qS.const cl = 1) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨qExpOne ℤ, ?_, fun _ ↦ dvd_zero _, fun _ ↦ rfl⟩
    rw [mulFnProd_empty, Finset.card_empty, Nat.cast_zero, zero_mul, qExp_one P]
    ext 𝔪
    · change (QExpansion.map (Int.castRingHom ℂ) (qExpOne ℤ)).coeff 𝔪 = (qExpOne ℂ).coeff 𝔪
      rw [QExpansion.map_coeff]; simp [qExpOne, QExpansion.coeff]
    · change (QExpansion.map (Int.castRingHom ℂ) (qExpOne ℤ)).const 𝔪 = (qExpOne ℂ).const 𝔪
      rw [QExpansion.map_const]; simp [qExpOne, QExpansion.const]
  | @insert i s hi ih =>
    obtain ⟨q₀, hq₀_eq, hq₀_c, hq₀_0⟩ := hq i (Finset.mem_insert_self i s)
    obtain ⟨qS, hqS_eq, hqS_c, hqS_0⟩ := ih
      (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hq j (Finset.mem_insert_of_mem hj))
    refine ⟨QExpansion.mul P q₀ qS, ?_, ?_, ?_⟩
    · rw [mulFnProd_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul, add_comm _ k, qExp_mulFn P (hf i (Finset.mem_insert_self i s))
          (mulFnProd_mem_ModularForms s k f fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
        QExpansion.map_mul, hq₀_eq, hqS_eq]
    · intro 𝔪
      simp only [QExpansion.mul, LinearMap.mk₂_apply, QExpansion.coeff]
      rw [hq₀_0, hqS_0, one_mul, mul_one]
      exact dvd_add (dvd_add (hqS_c 𝔪) (hq₀_c 𝔪))
        (Finset.dvd_sum fun _ _ ↦ dvd_mul_of_dvd_left (hq₀_c _) _)
    · intro cl
      change q₀.const cl * qS.const cl = 1
      rw [hq₀_0 cl, hqS_0 cl, one_mul]

private theorem constTermMap_mulFnProd_aux {ι : Type*} [DecidableEq ι] (P : PolarizationData F) (p : ℕ)
    (s : Finset ι) (k : ℤ) (f : ι → AdelicFn F)
    (hf : ∀ i ∈ s, f i ∈ ModularForms k (K1 1)) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    constTermMap P p (s.card * k) 1 (mulFnProd s f) g = ∏ i ∈ s, constTermMap P p k 1 (f i) g := by
  induction s using Finset.induction_on with
  | empty => simp [mulFnProd_empty, constTermMap_one]
  | @insert i s hi ih =>
    rw [mulFnProd_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, add_comm _ k, Finset.prod_insert hi,
      constTermMap_mulFn P p (hf i (Finset.mem_insert_self i s))
        (mulFnProd_mem_ModularForms s k f fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)) g,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- **`p`-Sylow norm + prime-to-`p` index average (ZERO division by `p^{v_p(h^+)}`):**
Given `Θ ∈ ModularForms k₀ (K1 1)` (`Even k₀`, `0 < k₀`) whose `G_1^+`-translates have integer
`q`-expansion `≡ (0, 1) (mod p)` and `constTermMap = 1` at all `g`, for every `m : ℕ` there exists
`N` such that for all `k' > 0` with `p^N * k₀ ∣ k'`, there exists `V ∈ ModularForms k' (K1 1)`
which is `G_1^+`-invariant, has `qV ∈ formsOver P k' (K1 1) ℤ_[p]` with `coeff ≡ 0 (mod p^(m+1))`,
`const cl = 1`, and `constTermMap P p k' 1 V g = 1` at every cusp `g ∈ GL₂(𝔸ᶠ)`. -/
theorem hasseLift_sylow_norm_p (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    {k₀ : ℕ} (_hk₀_pos : 0 < k₀) (hk₀_even : Even k₀)
    {Θ : AdelicFn F} (hΘ : Θ ∈ ModularForms k₀ (K1 1))
    (hΘ_q : ∀ a : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰),
      ∃ qa : QExpansion F ℤ,
        QExpansion.map (Int.castRingHom ℂ) qa = qExp P k₀ (diamondAct1 a Θ) ∧
        (∀ 𝔪, (p : ℤ) ∣ qa.coeff 𝔪) ∧ (∀ cl, qa.const cl = 1))
    (hΘ_g : ∀ g, constTermMap P p k₀ 1 Θ g = 1) (m : ℕ) :
    ∃ N : ℕ, ∀ k' : ℕ, 0 < k' → (p ^ N * k₀) ∣ k' →
      ∃ V : AdelicFn F, V ∈ ModularForms k' (K1 1) ∧
        (∀ 𝔞 : idealsPrimeTo (narrowRayModulus (1 : (Ideal (𝓞 F))⁰)), diamond 1 𝔞 V = V) ∧
        (∃ qV : QExpansion F ℤ_[p],
          qV ∈ formsOver P k' (K1 1) ℤ_[p] ∧
          (∀ 𝔪, (p : ℤ_[p]) ^ (m + 1) ∣ qV.coeff 𝔪) ∧
          (∀ cl, qV.const cl = 1) ∧
          (∃ qQ : QExpansion F ℚ,
            QExpansion.map (algebraMap ℚ ℂ) qQ = qExp P k' V ∧
            QExpansion.map (algebraMap ℚ ℚ_[p]) qQ = QExpansion.map (algebraMap ℤ_[p] ℚ_[p]) qV)) ∧
        (∀ g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F], constTermMap P p k' 1 V g = 1) := by
  have hp : Nat.Prime p := Fact.out
  let G := NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰)
  let _ : Fintype G := Fintype.ofFinite G
  let Pp : Sylow p G := Classical.arbitrary (Sylow p G)
  let _ : Fintype Pp := Fintype.ofFinite Pp
  let _ : DecidableEq Pp := Classical.decEq Pp
  let e : ℕ := (Nat.card G).factorization p
  have hPp_card : Nat.card Pp = p ^ e := Pp.card_eq_multiplicity
  have hPp_fin : (Finset.univ : Finset Pp).card = p ^ e := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hPp_card]
  let u : ℕ := Pp.toSubgroup.index
  have hG_eq : p ^ e * u = Nat.card G := by
    rw [← hPp_card]; exact Subgroup.card_mul_index Pp.toSubgroup
  have hu_pos : 0 < u := Nat.pos_of_ne_zero fun h ↦ by
    have : 0 < Nat.card G := Nat.card_pos
    rw [← hG_eq, h, mul_zero] at this; exact lt_irrefl 0 this
  have hu_ndvd : ¬ p ∣ u := fun hpu ↦ by
    have hpow : p ^ (e + 1) ∣ Nat.card G := by
      rw [← hG_eq, pow_succ]; exact mul_dvd_mul_left _ hpu
    have hle := (hp.pow_dvd_iff_le_factorization (Nat.card_pos (α := G)).ne').mp hpow
    omega
  have hu_unit : IsUnit (u : ℤ_[p]) := by
    by_contra hnu
    obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.mpr (hp.coprime_iff_not_dvd.mpr hu_ndvd).symm
    have h1 : (1 : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      have hab' : (a : ℤ_[p]) * (u : ℤ_[p]) + (b : ℤ_[p]) * (p : ℤ_[p]) = 1 := by exact_mod_cast hab
      rw [← hab']
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ ((IsLocalRing.mem_maximalIdeal _).mpr hnu))
        (Ideal.mul_mem_left _ _ ((IsLocalRing.mem_maximalIdeal _).mpr PadicInt.irreducible_p.not_isUnit))
    exact (IsLocalRing.maximalIdeal.isMaximal ℤ_[p]).ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  refine ⟨e + m, fun k' hk'_pos ⟨q, hq⟩ ↦ ?_⟩
  have hq_pos : 0 < q := Nat.pos_of_ne_zero fun hq0 ↦ by
    rw [hq0, mul_zero] at hq; exact hk'_pos.ne' hq
  let w_base : ℕ := (p ^ m * q) * k₀
  have hk'_eq : (p ^ e : ℤ) * (w_base : ℤ) = (k' : ℤ) := by
    exact_mod_cast (show p ^ e * w_base = k' by rw [hq, pow_add]; dsimp only [w_base]; ring)
  have hk'_even : Even (k' : ℤ) := by
    rw [← hk'_eq]; exact even_iff_two_dvd.mpr (dvd_mul_of_dvd_right (by
      exact_mod_cast dvd_mul_of_dvd_right hk₀_even.two_dvd _) _)
  have hw_even : Even (w_base : ℤ) :=
    even_iff_two_dvd.mpr (by exact_mod_cast dvd_mul_of_dvd_right hk₀_even.two_dvd _)
  let f₀ : AdelicFn F := fnPow Θ (p ^ m * q)
  have hf₀ : f₀ ∈ ModularForms w_base (K1 1) := by
    simpa [f₀, w_base, Nat.cast_mul] using fnPow_mem_ModularForms hΘ (p ^ m * q)
  let B₀ : AdelicFn F := mulFnProd (Finset.univ : Finset Pp) (fun a ↦ diamondAct1 a.1 f₀)
  have hB₀_mem : B₀ ∈ ModularForms ((Finset.univ : Finset Pp).card * (w_base : ℤ)) (K1 1) :=
    mulFnProd_mem_ModularForms Finset.univ w_base _ fun a _ ↦ diamondAct1_mem a.1 hf₀
  have hwt_eq : ((Finset.univ : Finset Pp).card * (w_base : ℤ)) = (k' : ℤ) := by
    rw [hPp_fin]; exact_mod_cast hk'_eq
  have hB_mem : B₀ ∈ ModularForms k' (K1 1) := hwt_eq ▸ hB₀_mem
  have hB_inv : ∀ x : Pp, diamondAct1 x.1 B₀ = B₀ := fun x ↦ by
    rw [diamondAct1_mulFnProd]
    have hperm : ∀ a : Pp, diamondAct1 x.1 (diamondAct1 a.1 f₀) =
        diamondAct1 (x * a).1 f₀ := fun a ↦ diamondAct1_mul hw_even x.1 a.1 hf₀
    ext z g; simp only [mulFnProd, hperm]; exact Fintype.prod_equiv (Equiv.mulLeft x) _ _ (fun _ ↦ rfl)
  have hqa_fnPow (a : G) :
      ∃ qa : QExpansion F ℤ,
        QExpansion.map (Int.castRingHom ℂ) qa = qExp P w_base (diamondAct1 a f₀) ∧
        (∀ 𝔪, (p : ℤ) ^ (m + 1) ∣ qa.coeff 𝔪) ∧ (∀ cl, qa.const cl = 1) := by
    obtain ⟨q0a, hq0a_eq, hq0a_c, hq0a_0⟩ := hΘ_q a
    have ha_mem := diamondAct1_mem a hΘ
    have ha_g : ∀ g, constTermMap P p k₀ 1 (diamondAct1 a Θ) g = 1 := fun g ↦ by
      rw [diamondAct1, constTermMap_diamond P p (rep1 a) hΘ]; exact hΘ_g _
    obtain ⟨qFa, hqFa_eq, hqFa_c, hqFa_0, _⟩ :=
      fnPow_p_pow_congruence P p ha_mem hq0a_eq hq0a_c hq0a_0 ha_g m q hq_pos
    refine ⟨qFa, ?_, hqFa_c, hqFa_0⟩
    rw [hqFa_eq, diamondAct1_fnPow]; simp only [w_base, Nat.cast_mul]
  have hB_g : ∀ g, constTermMap P p k' 1 B₀ g = 1 := fun g ↦ by
    rw [← hwt_eq, constTermMap_mulFnProd_aux P p Finset.univ w_base _
      (fun a _ ↦ diamondAct1_mem a.1 hf₀) g]
    refine Finset.prod_eq_one fun a _ ↦ ?_
    rw [show f₀ = fnPow Θ (p ^ m * q) from rfl, diamondAct1_fnPow a.1 Θ (p ^ m * q)]
    have ha_g : constTermMap P p k₀ 1 (diamondAct1 a.1 Θ) g = 1 := by
      rw [diamondAct1, constTermMap_diamond P p (rep1 a) hΘ]; exact hΘ_g _
    have hpow_g : constTermMap P p ((p ^ m * q : ℕ) * (k₀ : ℤ)) 1
        (fnPow (diamondAct1 a.1 Θ) (p ^ m * q)) g = 1 := by
      rw [constTermMap_fnPow P p (diamondAct1_mem a.1 hΘ) g, ha_g, one_pow]
    simpa [w_base, Nat.cast_mul] using hpow_g
  let Q := G ⧸ Pp.toSubgroup
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : DecidableEq Q := Classical.decEq Q
  have hQ_card : (Finset.univ : Finset Q).card = u := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; rfl
  let S : AdelicFn F := ∑ b : Q, diamondAct1 b.out B₀
  have hS_mem : S ∈ ModularForms k' (K1 1) :=
    Submodule.sum_mem _ fun b _ ↦ diamondAct1_mem b.out hB_mem
  have hS_inv : ∀ a : G, diamondAct1 a S = S := fun a ↦ by
    dsimp only [S]; rw [map_sum]
    have hcos : ∀ b : Q, diamondAct1 a (diamondAct1 b.out B₀) =
        diamondAct1 (a • b).out B₀ := fun b ↦ by
      rw [diamondAct1_mul hk'_even a b.out hB_mem]
      have hsame : QuotientGroup.mk (s := Pp.toSubgroup) (a * b.out) =
          QuotientGroup.mk (s := Pp.toSubgroup) (a • b).out := by
        rw [QuotientGroup.out_eq']
        change (QuotientGroup.mk a : Q) * QuotientGroup.mk b.out = a • b
        rw [QuotientGroup.out_eq']; rfl
      have hmemP : ((a • b).out)⁻¹ * (a * b.out) ∈ Pp.toSubgroup := by
        rw [← QuotientGroup.eq]; exact hsame.symm
      let x : Pp := ⟨((a • b).out)⁻¹ * (a * b.out), hmemP⟩
      have hmul : (a • b).out * x.1 = a * b.out := by dsimp [x]; group
      rw [← hmul, ← diamondAct1_mul hk'_even (a • b).out x.1 hB_mem, hB_inv x]
    simp_rw [hcos]; exact Fintype.sum_equiv (MulAction.toPerm a) _ _ (fun _ ↦ rfl)
  have hB_translate (c : G) :
      diamondAct1 c B₀ = mulFnProd Finset.univ (fun a : Pp ↦ diamondAct1 (c * a.1) f₀) := by
    rw [diamondAct1_mulFnProd]
    exact congrArg (mulFnProd Finset.univ) (funext fun a ↦ diamondAct1_mul hw_even c a.1 hf₀)
  have hB_translate_q (c : G) :
      ∃ qBc : QExpansion F ℤ,
        QExpansion.map (Int.castRingHom ℂ) qBc = qExp P k' (diamondAct1 c B₀) ∧
        (∀ 𝔪, (p : ℤ) ^ (m + 1) ∣ qBc.coeff 𝔪) ∧ (∀ cl, qBc.const cl = 1) := by
    rw [hB_translate c]
    obtain ⟨qBc, hqBc_eq, hqBc_c, hqBc_0⟩ :=
      qExp_mulFnProd_one_mod_p P p Finset.univ w_base (m + 1) (fun a : Pp ↦ diamondAct1 (c * a.1) f₀)
        (fun a _ ↦ diamondAct1_mem (c * a.1) hf₀) (fun a _ ↦ hqa_fnPow (c * a.1))
    refine ⟨qBc, ?_, hqBc_c, hqBc_0⟩; rw [hqBc_eq, hwt_eq]
  choose qBc hqBc_eq hqBc_c hqBc_0 using fun b : Q ↦ hB_translate_q b.out
  let qS : QExpansion F ℤ := ∑ b : Q, qBc b
  have hqS_C : QExpansion.map (Int.castRingHom ℂ) qS = qExp P k' S := by
    simp only [qS, map_sum, hqBc_eq]
    change ∑ b : Q, qExpLinear P k' ⟨diamondAct1 b.out B₀,
      ModularForms_le_holomorphic k' (K1 1) (diamondAct1_mem b.out hB_mem)⟩ =
      qExpLinear P k' ⟨S, ModularForms_le_holomorphic k' (K1 1) hS_mem⟩
    rw [← map_sum]; congr 1; ext z g; simp [S, Finset.sum_apply]
  have hqS_int : qS ∈ integralQExp P k' (K1 1) := by
    rw [integralQExp, AddSubgroup.mem_comap, hqS_C]
    exact ⟨⟨S, ModularForms_le_holomorphic k' (K1 1) hS_mem⟩, hS_mem, rfl⟩
  have hqS_c : ∀ 𝔪, (p : ℤ) ^ (m + 1) ∣ qS.coeff 𝔪 := fun 𝔪 ↦ by
    simp only [qS, QExpansion.coeff, Prod.fst_sum, Finset.sum_apply]
    exact Finset.dvd_sum fun b _ ↦ hqBc_c b 𝔪
  have hqS_0 : ∀ cl, qS.const cl = u := fun cl ↦ by
    have hsum_const : qS.const cl = ∑ b : Q, (qBc b).const cl := by
      simp [qS, QExpansion.const, Prod.snd_sum, Finset.sum_apply]
    rw [hsum_const]; simp [hqBc_0, hQ_card]
  let V : AdelicFn F := (u : ℂ)⁻¹ • S
  have hV_mem : V ∈ ModularForms k' (K1 1) := Submodule.smul_mem _ _ hS_mem
  have hV_dia : ∀ 𝔞 : idealsPrimeTo (narrowRayModulus (1 : (Ideal (𝓞 F))⁰)), diamond 1 𝔞 V = V := by
    intro 𝔞
    have hd := hS_inv (rayClassMk (narrowRayModulus 1) 𝔞)
    rw [diamondAct1_eq hk'_even _ 𝔞 rfl hS_mem] at hd
    change diamond 1 𝔞 ((u : ℂ)⁻¹ • S) = (u : ℂ)⁻¹ • S; rw [map_smul, hd]
  let uInv : ℤ_[p] := (hu_unit.unit⁻¹ : ℤ_[p]ˣ)
  let qV : QExpansion F ℤ_[p] := uInv • QExpansion.map (Int.castRingHom ℤ_[p]) qS
  have hqV_mem : qV ∈ formsOver P k' (K1 1) ℤ_[p] :=
    Submodule.smul_mem _ uInv (Submodule.subset_span ⟨qS, hqS_int, rfl⟩)
  have hqV_c : ∀ 𝔪, (p : ℤ_[p]) ^ (m + 1) ∣ qV.coeff 𝔪 := fun 𝔪 ↦ by
    obtain ⟨c, hc⟩ := hqS_c 𝔪
    refine ⟨uInv * (c : ℤ_[p]), ?_⟩
    change uInv * (qS.coeff 𝔪 : ℤ_[p]) = (p : ℤ_[p]) ^ (m + 1) * (uInv * (c : ℤ_[p]))
    rw [hc, Int.cast_mul, Int.cast_pow, Int.cast_natCast]; ring
  have hqV_0 : ∀ cl, qV.const cl = 1 := fun cl ↦ by
    change uInv * (qS.const cl : ℤ_[p]) = 1
    rw [hqS_0 cl, Int.cast_natCast]; exact hu_unit.unit.inv_mul
  let qQ : QExpansion F ℚ := (u : ℚ)⁻¹ • QExpansion.map (Int.castRingHom ℚ) qS
  have hqQ_C : QExpansion.map (algebraMap ℚ ℂ) qQ = qExp P k' V := by
    have hsm : (⟨(u : ℂ)⁻¹ • S, ModularForms_le_holomorphic k' (K1 1) hV_mem⟩ :
        holomorphicSubmodule) = (u : ℂ)⁻¹ • ⟨S, ModularForms_le_holomorphic k' (K1 1) hS_mem⟩ := rfl
    ext 𝔪
    · change algebraMap ℚ ℂ ((u : ℚ)⁻¹ * qS.coeff 𝔪) =
        (qExpLinear P k' ⟨(u : ℂ)⁻¹ • S, ModularForms_le_holomorphic k' (K1 1) hV_mem⟩).coeff 𝔪
      rw [hsm, map_smul, map_mul, map_inv₀, map_natCast]
      exact congrArg ((u : ℂ)⁻¹ * ·) (congrArg (fun q : QExpansion F ℂ ↦ q.coeff 𝔪) hqS_C)
    · change algebraMap ℚ ℂ ((u : ℚ)⁻¹ * qS.const 𝔪) =
        (qExpLinear P k' ⟨(u : ℂ)⁻¹ • S, ModularForms_le_holomorphic k' (K1 1) hV_mem⟩).const 𝔪
      rw [hsm, map_smul, map_mul, map_inv₀, map_natCast]
      exact congrArg ((u : ℂ)⁻¹ * ·) (congrArg (fun q : QExpansion F ℂ ↦ q.const 𝔪) hqS_C)
  have hqQ_p : QExpansion.map (algebraMap ℚ ℚ_[p]) qQ =
      QExpansion.map (algebraMap ℤ_[p] ℚ_[p]) qV := by
    have hu_eq : algebraMap ℤ_[p] ℚ_[p] uInv = ((u : ℚ_[p])⁻¹) := by
      apply eq_inv_of_mul_eq_one_left
      rw [← map_natCast (algebraMap ℤ_[p] ℚ_[p]) u, ← map_mul,
        show uInv * (u : ℤ_[p]) = 1 from hu_unit.unit.inv_mul, map_one]
    ext 𝔪
    · change algebraMap ℚ ℚ_[p] ((u : ℚ)⁻¹ * qS.coeff 𝔪) = algebraMap ℤ_[p] ℚ_[p] (uInv * qS.coeff 𝔪)
      rw [map_mul, map_mul, map_inv₀, map_natCast, hu_eq]; simp only [map_intCast]
    · change algebraMap ℚ ℚ_[p] ((u : ℚ)⁻¹ * qS.const 𝔪) = algebraMap ℤ_[p] ℚ_[p] (uInv * qS.const 𝔪)
      rw [map_mul, map_mul, map_inv₀, map_natCast, hu_eq]; simp only [map_intCast]
  have hV_g : ∀ g, constTermMap P p k' 1 V g = 1 := fun g ↦ by
    have hS_g : constTermMap P p k' 1 S g = (u : ℂ) := by
      rw [show S = ∑ b ∈ (Finset.univ : Finset Q), diamondAct1 b.out B₀ from rfl,
        constTermMap_sum_one P p Finset.univ _ (fun b _ ↦ diamondAct1_mem b.out hB_mem) g]
      have hterm (b : Q) : constTermMap P p k' 1 (diamondAct1 b.out B₀) g = 1 := by
        rw [diamondAct1, constTermMap_diamond P p (rep1 b.out) hB_mem]; exact hB_g _
      simp [hterm, hQ_card]
    rw [show V = (u : ℂ)⁻¹ • S from rfl, constTermMap_smul_one P p (u : ℂ)⁻¹ hS_mem g,
      hS_g, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hu_pos.ne')]
  exact ⟨V, hV_mem, hV_dia, ⟨qV, hqV_mem, hqV_c, hqV_0, ⟨qQ, hqQ_C, hqQ_p⟩⟩, hV_g⟩

end SylowCongruence

end Lib.HilbertModularForms.Silliman.ThetaGeneric
