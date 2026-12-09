module

public import Lib.HilbertModularForms.Interface.GeometricHMFEngine
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Lib.BrumerStark.Ribet.NonZeroDivisor
import Lib.HilbertModularForms.Silliman.Sil24Lifting
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.TypeStar

/-!
# Repaired `BS2 Lemma 5.1` and `Sil24 Theorem 8.10`: Hasse-Invariant Lifts mod `p^m`

Constructs, for every prime `p` (including `p = 2` and `p ∣ d_F`) and every `m : ℕ`, a threshold
`N : ℕ` such that for every `k' > 0` divisible by `(p - 1) * p^N`, there exists a level-`1`,
trivial-character algebraic Hilbert modular form `V : D.AlgHMF k' 1 ℤ_[p]` congruent to `1`
modulo `p^m` in `q`-expansion and at every cusp constant term.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman

open AlgebraicGeometry CategoryTheory NumberField Lib.BrumerStark
open IsDedekindDomain.FiniteAdeleRing
open scoped HilbertModularForms nonZeroDivisors NumberField

/-! ### 1. Binomial perturbation for `QExpansion.mul` and commutative-ring powers -/

section Perturbation

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Formal unit `q`-expansion: all non-constant coefficients `0`, all constant terms `1`. -/
def qExpOne (A : Type*) [CommRing A] : QExpansion F A := (0, fun _ ↦ 1)

theorem qExp_mul_one_left (P : PolarizationData F) {A : Type*} [CommRing A] (x : QExpansion F A) :
    QExpansion.mul P (qExpOne A) x = x :=
  Prod.ext (funext fun _ ↦ by simp [QExpansion.mul, qExpOne, QExpansion.coeff, QExpansion.const])
    (funext fun _ ↦ by simp [QExpansion.mul, qExpOne, QExpansion.const])
theorem qExp_mul_one_right (P : PolarizationData F) {A : Type*} [CommRing A] (x : QExpansion F A) :
    QExpansion.mul P x (qExpOne A) = x :=
  Prod.ext (funext fun _ ↦ by simp [QExpansion.mul, qExpOne, QExpansion.coeff, QExpansion.const])
    (funext fun _ ↦ by simp [QExpansion.mul, qExpOne, QExpansion.const])
/-- Left-associated formal `q`-expansion power. -/
def qExpPow (P : PolarizationData F) {A : Type*} [CommRing A] (x : QExpansion F A) : ℕ → QExpansion F A
  | 0 => qExpOne A
  | n + 1 => QExpansion.mul P (qExpPow P x n) x
theorem qExpPow_one_add_smul (P : PolarizationData F) {A : Type*} [CommRing A]
    (a : A) (r : QExpansion F A) : ∀ n : ℕ, ∃ E : QExpansion F A,
      qExpPow P (qExpOne A + a • r) n = qExpOne A + (n : A) • (a • r) + a ^ 2 • E
  | 0 => ⟨0, by simp [qExpPow]⟩
  | n + 1 => by
      obtain ⟨E, hE⟩ := qExpPow_one_add_smul P a r n
      refine ⟨E + (n : A) • QExpansion.mul P r r + a • QExpansion.mul P E r, ?_⟩
      simp only [qExpPow, hE, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
        qExp_mul_one_left, qExp_mul_one_right, Nat.cast_add, Nat.cast_one, smul_add, add_smul, one_smul]
      rw [show a • ((n : A) • (a • QExpansion.mul P r r)) = a ^ 2 • ((n : A) • QExpansion.mul P r r) by
            simp only [smul_smul]; congr 1; ring,
          show a • (a ^ 2 • QExpansion.mul P E r) = a ^ 2 • (a • QExpansion.mul P E r) by
            simp only [smul_smul]; congr 1; ring]; abel
theorem ring_pow_one_add_mul {A : Type*} [CommRing A] (a t : A) :
    ∀ n : ℕ, ∃ e : A, (1 + a * t) ^ n = 1 + (n : A) * (a * t) + a ^ 2 * e
  | 0 => ⟨0, by simp⟩
  | n + 1 => by
      obtain ⟨e, he⟩ := ring_pow_one_add_mul a t n
      refine ⟨e + (n : A) * t ^ 2 + a * t * e, ?_⟩; rw [pow_succ, he]; push_cast; ring
theorem qExpPow_p_one_mod (P : PolarizationData F) {A : Type*} [CommRing A]
    (p : ℕ) {d : ℕ} (hd : 1 ≤ d) {x : QExpansion F A}
    (hcoeff : ∀ 𝔪, (p : A) ^ d ∣ x.coeff 𝔪) (hconst : ∀ c, (p : A) ^ d ∣ x.const c - 1) :
    (∀ 𝔪, (p : A) ^ (d + 1) ∣ (qExpPow P x p).coeff 𝔪) ∧
    (∀ c, (p : A) ^ (d + 1) ∣ (qExpPow P x p).const c - 1) := by
  choose rc hrc using hcoeff; choose r0 hr0 using hconst; let r : QExpansion F A := (rc, r0)
  have hx : x = qExpOne A + (p : A) ^ d • r :=
    Prod.ext (funext fun 𝔪 ↦ by simpa [qExpOne, r, QExpansion.coeff] using hrc 𝔪)
      (funext fun c ↦ by
        have h : x.const c = 1 + (p : A) ^ d * r0 c := by linear_combination hr0 c
        simpa [qExpOne, r, QExpansion.const] using h)
  obtain ⟨E, hE⟩ := qExpPow_one_add_smul P ((p : A) ^ d) r p; rw [hx, hE]
  have h2d : ((p : A) ^ d) ^ 2 = (p : A) ^ (d + 1) * (p : A) ^ (d - 1) := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  refine ⟨fun 𝔪 ↦ ⟨r.coeff 𝔪 + (p : A) ^ (d - 1) * E.coeff 𝔪, ?_⟩,
    fun c ↦ ⟨r.const c + (p : A) ^ (d - 1) * E.const c, ?_⟩⟩
  · simp only [QExpansion.coeff, qExpOne, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, zero_add, h2d, pow_succ']; ring
  · simp only [QExpansion.const, qExpOne, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, h2d, pow_succ']; ring
theorem ring_pow_p_one_mod {A : Type*} [CommRing A] (p : ℕ) {d : ℕ} (hd : 1 ≤ d)
    {x : A} (hx : (p : A) ^ d ∣ x - 1) : (p : A) ^ (d + 1) ∣ x ^ p - 1 := by
  obtain ⟨t, ht⟩ := hx; obtain ⟨e, he⟩ := ring_pow_one_add_mul ((p : A) ^ d) t p
  have h2d : ((p : A) ^ d) ^ 2 = (p : A) ^ (d + 1) * (p : A) ^ (d - 1) := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  refine ⟨t + (p : A) ^ (d - 1) * e, ?_⟩
  rw [show x = 1 + (p : A) ^ d * t by linear_combination ht, he, h2d, pow_succ']; ring

end Perturbation

/-! ### 2. Iterated powers on `AuxFullLevelGeom` and `ℤ_[p]`-divisibility descent -/

section FullPowers

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {D : AlgHMFData p F P}

/-- Weight cast for global sections of `G.ℒ'`. -/
def castFull (G : AuxFullLevelGeom D) {k₁ k₂ : ℕ} (h : k₁ = k₂)
    (x : Γ((G.ℒ' k₁).obj, ⊤)) : Γ((G.ℒ' k₂).obj, ⊤) := h ▸ x

theorem qexpFull_castFull (G : AuxFullLevelGeom D) {k₁ k₂ : ℕ} (h : k₁ = k₂)
    (x : Γ((G.ℒ' k₁).obj, ⊤)) : G.qexpFull k₂ (castFull G h x) = G.qexpFull k₁ x := by cases h; rfl

theorem constFull_castFull (G : AuxFullLevelGeom D) {k₁ k₂ : ℕ} (h : k₁ = k₂)
    (x : Γ((G.ℒ' k₁).obj, ⊤)) : G.constFull k₂ (castFull G h x) = G.constFull k₁ x := by cases h; rfl

/-- `(n + 1)`-th power of a section of `G.ℒ' k`. -/
def fullPowSucc (G : AuxFullLevelGeom D) {k : ℕ} (x : Γ((G.ℒ' k).obj, ⊤)) :
    ∀ n : ℕ, Γ((G.ℒ' ((n + 1) * k)).obj, ⊤)
  | 0 => castFull G (one_mul k).symm x
  | n + 1 => castFull G (by ring) (G.mulFull (fullPowSucc G x n) x)

theorem qexpFull_fullPowSucc (G : AuxFullLevelGeom D) {k : ℕ} (x : Γ((G.ℒ' k).obj, ⊤)) :
    ∀ n : ℕ, G.qexpFull ((n + 1) * k) (fullPowSucc G x n) = qExpPow P (G.qexpFull k x) (n + 1)
  | 0 => by simp [fullPowSucc, qexpFull_castFull, qExpPow, qExp_mul_one_left]
  | n + 1 => by simp only [fullPowSucc, qexpFull_castFull, G.qexpFull_mulFull, qexpFull_fullPowSucc G x n, qExpPow]

theorem constFull_fullPowSucc (G : AuxFullLevelGeom D) {k : ℕ} (x : Γ((G.ℒ' k).obj, ⊤))
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    ∀ n : ℕ, G.constFull ((n + 1) * k) (fullPowSucc G x n) g = (G.constFull k x g) ^ (n + 1)
  | 0 => by simp [fullPowSucc, constFull_castFull]
  | n + 1 => by simp only [fullPowSucc, constFull_castFull, G.constFull_mulFull, constFull_fullPowSucc G x g n, pow_succ]

/-- Iterated `p^M`-th power of a section of `G.ℒ' k`. -/
def fullPowPPow (G : AuxFullLevelGeom D) {k : ℕ} (x : Γ((G.ℒ' k).obj, ⊤)) :
    ∀ M : ℕ, Γ((G.ℒ' (p ^ M * k)).obj, ⊤)
  | 0 => castFull G (show k = p ^ 0 * k by rw [pow_zero, one_mul]) x
  | M + 1 => castFull G
      (show (p - 1 + 1) * (p ^ M * k) = p ^ (M + 1) * k by
        rw [Nat.sub_add_cancel (Fact.out : Nat.Prime p).one_le, pow_succ', mul_assoc])
      (fullPowSucc G (fullPowPPow G x M) (p - 1))

theorem fullPowPPow_one_mod (G : AuxFullLevelGeom D) {k : ℕ} (x : Γ((G.ℒ' k).obj, ⊤))
    (hc : ∀ 𝔪, (p : G.O_N) ∣ (G.qexpFull k x).coeff 𝔪)
    (h0 : ∀ c, (p : G.O_N) ∣ (G.qexpFull k x).const c - 1)
    (hg : ∀ g, (p : G.O_N) ∣ G.constFull k x g - 1) :
    ∀ M : ℕ,
      (∀ 𝔪, (p : G.O_N) ^ (M + 1) ∣ (G.qexpFull (p ^ M * k) (fullPowPPow G x M)).coeff 𝔪) ∧
      (∀ c, (p : G.O_N) ^ (M + 1) ∣ (G.qexpFull (p ^ M * k) (fullPowPPow G x M)).const c - 1) ∧
      (∀ g, (p : G.O_N) ^ (M + 1) ∣ G.constFull (p ^ M * k) (fullPowPPow G x M) g - 1)
  | 0 => ⟨fun 𝔪 ↦ by rw [fullPowPPow, qexpFull_castFull, zero_add, pow_one]; exact hc 𝔪,
      fun c ↦ by rw [fullPowPPow, qexpFull_castFull, zero_add, pow_one]; exact h0 c,
      fun g ↦ by rw [fullPowPPow, constFull_castFull, zero_add, pow_one]; exact hg g⟩
  | M + 1 => by
      obtain ⟨ihc, ih0, ihg⟩ := fullPowPPow_one_mod G x hc h0 hg M
      have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel (Fact.out : Nat.Prime p).one_le
      have hq : G.qexpFull (p ^ (M + 1) * k) (fullPowPPow G x (M + 1)) =
          qExpPow P (G.qexpFull (p ^ M * k) (fullPowPPow G x M)) p := by
        simp only [fullPowPPow, qexpFull_castFull, qexpFull_fullPowSucc, hp1]
      have hcf (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
          G.constFull (p ^ (M + 1) * k) (fullPowPPow G x (M + 1)) g =
            (G.constFull (p ^ M * k) (fullPowPPow G x M) g) ^ p := by
        simp only [fullPowPPow, constFull_castFull, constFull_fullPowSucc, hp1]
      obtain ⟨hqc, hq0⟩ := qExpPow_p_one_mod P p (Nat.succ_le_succ (Nat.zero_le M)) ihc ih0
      exact ⟨fun 𝔪 ↦ hq ▸ hqc 𝔪, fun c ↦ hq ▸ hq0 c,
        fun g ↦ hcf g ▸ ring_pow_p_one_mod p (Nat.succ_le_succ (Nat.zero_le M)) (ihg g)⟩

/-- In any finite `ℤ_[p]`-DVR `O`, `(p : O)^M ∣ algebraMap x` implies `(p : ℤ_[p])^M ∣ x`. -/
theorem padicInt_pow_dvd_of_algebraMap_dvd {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] {M : ℕ} {x : ℤ_[p]}
    (hdvd : (p : O) ^ M ∣ algebraMap ℤ_[p] O x) : (p : ℤ_[p]) ^ M ∣ x := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨r, v, hxr⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx PadicInt.irreducible_p
  by_cases hMr : M ≤ r
  · rw [hxr]; exact dvd_mul_of_dvd_right (pow_dvd_pow _ hMr) _
  · exfalso
    have hlt : r < M := not_le.mp hMr
    have h1 : (p : O) ^ r * (p : O) ^ (M - r) ∣ (p : O) ^ r * algebraMap ℤ_[p] O (v : ℤ_[p]) := by
      rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_comm]; simpa [hxr] using hdvd
    have hpO_ne : (p : O) ≠ 0 := fun h0 ↦
      (Nat.cast_ne_zero (R := ℤ_[p]).mpr (Fact.out : Nat.Prime p).ne_zero)
        (Ribet.algebraMap_padicInt_injective_of_dvr (O := O) (by simpa using h0))
    have hunit : IsUnit (p : O) := isUnit_of_dvd_unit
      (dvd_trans (dvd_pow_self _ (Nat.sub_ne_zero_of_lt hlt))
        ((mul_dvd_mul_iff_left (pow_ne_zero r hpO_ne)).mp h1))
      ((IsUnit.map (algebraMap ℤ_[p] O)) v.isUnit)
    have hsmul : (⊤ : Submodule ℤ_[p] O) ≤
        IsLocalRing.maximalIdeal ℤ_[p] • (⊤ : Submodule ℤ_[p] O) := fun y _ ↦ by
      have hp_mem : (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] :=
        (IsLocalRing.mem_maximalIdeal _).mpr PadicInt.irreducible_p.not_isUnit
      rw [show y = (p : ℤ_[p]) • ((hunit.unit⁻¹ : Oˣ) * y) by
        rw [Algebra.smul_def, map_natCast, ← mul_assoc, hunit.mul_val_inv, one_mul]]
      exact Submodule.smul_mem_smul hp_mem Submodule.mem_top
    have hbot := Submodule.eq_bot_of_le_smul_of_le_jacobson (IsLocalRing.maximalIdeal ℤ_[p])
      (⊤ : Submodule ℤ_[p] O) Module.Finite.fg_top hsmul
      (IsLocalRing.ringJacobson_eq_maximalIdeal ℤ_[p]).symm.le
    exact one_ne_zero ((Submodule.mem_bot ℤ_[p]).mp (hbot ▸ (Submodule.mem_top : (1 : O) ∈ ⊤)))

end FullPowers

/-! ### 3. Repaired `BS2 Lemma 5.1` / `Sil24 Theorem 8.10` -/

section HasseLift

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F}

/-- **Repaired `BS2 Lemma 5.1` / `Sil24 Theorem 8.10`:** For every prime `p` (including `p = 2`
and `p ∣ d_F`) and every `m : ℕ`, there exists `N : ℕ` such that for every `k' > 0` divisible by
`(p - 1) * p^N`, there is a level-`1`, trivial-character algebraic Hilbert modular form
`V : D.AlgHMF k' 1 ℤ_[p]` congruent to `1` modulo `p^m` in `q`-expansion and at every cusp. -/
theorem exists_hasse_lift_mod_pow (D : AlgHMFData p F P) (G : AuxFullLevelGeom D) (m : ℕ) :
    ∃ N : ℕ, ∀ k' : ℕ, 0 < k' → (p - 1) * p ^ N ∣ k' →
      ∃ V : D.AlgHMF k' 1 ℤ_[p],
        (∀ a : NarrowRayClassGroup 1, D.diamondAlg k' 1 ℤ_[p] a V = V) ∧
        (∀ 𝔪 : (Ideal (𝓞 F))⁰, (p : ℤ_[p]) ^ m ∣ (D.qexpAlg k' 1 ℤ_[p] V).coeff 𝔪) ∧
        (∀ c : NarrowClassGroup F, (p : ℤ_[p]) ^ m ∣ (D.qexpAlg k' 1 ℤ_[p] V).const c - 1) ∧
        (∀ g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F],
          (p : ℤ_[p]) ^ m ∣
            D.constAlg k' 1 ℤ_[p] 1 (isPrimitiveRoot_one_cuspRootOrder_one p ℤ_[p]) ℤ_[p] V g - 1) := by
  have hp : Nat.Prime p := Fact.out
  obtain ⟨k_lift, hk_lift⟩ := sil24_thm_8_5 G
  let M₁ : ℕ := max 1 k_lift
  have hM₁_ge : k_lift ≤ (p - 1) * p ^ M₁ := (le_max_right 1 k_lift).trans <|
    (show M₁ ≤ 1 * p ^ M₁ by simpa using (Nat.lt_pow_self hp.one_lt).le).trans
      (Nat.mul_le_mul_right _ (Nat.sub_pos_of_lt hp.one_lt))
  have hM₁_even : Even ((p - 1) * p ^ M₁) := by
    rcases hp.eq_two_or_odd' with rfl | hodd
    · exact even_iff_two_dvd.mpr
        (dvd_mul_of_dvd_right (dvd_pow_self 2 (by have := le_max_left 1 k_lift; omega)) _)
    · exact (Nat.Odd.sub_odd hodd odd_one).mul_right _
  let _ : Fintype G.Δ := Fintype.ofFinite G.Δ
  have hΔ_pos : 0 < Nat.card G.Δ := Nat.card_pos
  let e : ℕ := (Nat.card G.Δ).factorization p; let u : ℕ := Nat.card G.Δ / p ^ e
  have hΔ_eq : Nat.card G.Δ = p ^ e * u := (Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm
  have hu_ndvd : ¬ p ∣ u := fun hpu ↦ by
    have hpow : p ^ (e + 1) ∣ Nat.card G.Δ := by rw [hΔ_eq, pow_succ]; exact mul_dvd_mul_left _ hpu
    have hle := (hp.pow_dvd_iff_le_factorization hΔ_pos.ne').mp hpow; omega
  have hu_unit : IsUnit (u : ℤ_[p]) := by
    by_contra hnu
    obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.mpr (hp.coprime_iff_not_dvd.mpr hu_ndvd).symm
    have h1 : (1 : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      have hab' : (a : ℤ_[p]) * (u : ℤ_[p]) + (b : ℤ_[p]) * (p : ℤ_[p]) = 1 := by exact_mod_cast hab
      rw [← hab']
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ ((IsLocalRing.mem_maximalIdeal _).mpr hnu))
        (Ideal.mul_mem_left _ _ ((IsLocalRing.mem_maximalIdeal _).mpr PadicInt.irreducible_p.not_isUnit))
    exact (IsLocalRing.maximalIdeal.isMaximal ℤ_[p]).ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  let M : ℕ := m + e
  refine ⟨M₁ + M, fun k' hk'_pos ⟨q, hq⟩ ↦ ?_⟩
  have hq_pos : 0 < q := Nat.pos_of_ne_zero fun hq0 ↦ by rw [hq0, mul_zero] at hq; exact hk'_pos.ne' hq
  let n : ℕ := p ^ M₁ * q; let w : ℕ := n * (p - 1)
  have hk'_eq : p ^ M * w = k' := by rw [hq, pow_add]; dsimp only [w, n]; ring
  have hw_ge : k_lift ≤ w := hM₁_ge.trans (by
    calc (p - 1) * p ^ M₁ = p ^ M₁ * 1 * (p - 1) := by ring
      _ ≤ p ^ M₁ * q * (p - 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hq_pos))
  have hk'_even : Even k' := by
    rw [hq, pow_add, show (p - 1) * (p ^ M₁ * p ^ M) * q = (p - 1) * p ^ M₁ * (p ^ M * q) by ring]
    exact hM₁_even.mul_right _
  obtain ⟨A₀, hA₀⟩ := hk_lift w hw_ge (G.hasseFullPow n)
  obtain ⟨hc0, h00, hg0⟩ := G.lift_hasseFullPow_mod_p n A₀ hA₀
  let A : Γ((G.ℒ' k').obj, ⊤) := castFull G hk'_eq (fullPowPPow G A₀ M)
  obtain ⟨hAc1, hA01, hAg1⟩ := fullPowPPow_one_mod G A₀ hc0 h00 hg0 M
  have hAc (𝔪) : (p : G.O_N) ^ M ∣ (G.qexpFull k' A).coeff 𝔪 :=
    dvd_trans (pow_dvd_pow _ (Nat.le_succ M)) (by simpa [A, qexpFull_castFull] using hAc1 𝔪)
  have hA0 (c) : (p : G.O_N) ^ M ∣ (G.qexpFull k' A).const c - 1 :=
    dvd_trans (pow_dvd_pow _ (Nat.le_succ M)) (by simpa [A, qexpFull_castFull] using hA01 c)
  have hAg (g) : (p : G.O_N) ^ M ∣ G.constFull k' A g - 1 :=
    dvd_trans (pow_dvd_pow _ (Nat.le_succ M)) (by simpa [A, constFull_castFull] using hAg1 g)
  let S : Γ((G.ℒ' k').obj, ⊤) := ∑ δ : G.Δ, G.act k' δ A
  have hS_inv (δ' : G.Δ) : G.act k' δ' S = S := by
    dsimp only [S]; rw [map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft δ') _ _ fun δ ↦ by simp [map_mul]
  obtain ⟨S₁, hS₁_dia, hS₁_qexp, hS₁_const⟩ := G.descend_invariants k' hk'_even hk'_pos S hS_inv
  have hS_coeff (𝔪 : (Ideal (𝓞 F))⁰) : (p : ℤ_[p]) ^ M ∣ (D.qexpAlg k' 1 ℤ_[p] S₁).coeff 𝔪 := by
    apply padicInt_pow_dvd_of_algebraMap_dvd (O := G.O_N)
    rw [show algebraMap ℤ_[p] G.O_N ((D.qexpAlg k' 1 ℤ_[p] S₁).coeff 𝔪) = (G.qexpFull k' S).coeff 𝔪
      by simpa [QExpansion.map, QExpansion.coeff] using congrFun (congrArg Prod.fst hS₁_qexp) 𝔪]
    simp only [S, map_sum, QExpansion.coeff, Prod.fst_sum, Finset.sum_apply]
    exact Finset.dvd_sum fun δ _ ↦ (G.act_preserves_one_mod k' hk'_even M δ A hAc hA0 hAg).1 𝔪
  have hS_const0 (c : NarrowClassGroup F) :
      (p : ℤ_[p]) ^ M ∣ (D.qexpAlg k' 1 ℤ_[p] S₁).const c - (Nat.card G.Δ : ℤ_[p]) := by
    apply padicInt_pow_dvd_of_algebraMap_dvd (O := G.O_N)
    rw [map_sub, map_natCast,
      show algebraMap ℤ_[p] G.O_N ((D.qexpAlg k' 1 ℤ_[p] S₁).const c) = (G.qexpFull k' S).const c
        by simpa [QExpansion.map, QExpansion.const] using congrFun (congrArg Prod.snd hS₁_qexp) c,
      show (G.qexpFull k' S).const c - (Nat.card G.Δ : G.O_N) =
        ∑ δ : G.Δ, ((G.qexpFull k' (G.act k' δ A)).const c - 1) by
        simp [S, QExpansion.const, Prod.snd_sum, Finset.sum_sub_distrib, Nat.card_eq_fintype_card]]
    exact Finset.dvd_sum fun δ _ ↦ (G.act_preserves_one_mod k' hk'_even M δ A hAc hA0 hAg).2.1 c
  have hS_constg (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
      (p : ℤ_[p]) ^ M ∣
        D.constAlg k' 1 ℤ_[p] 1 (isPrimitiveRoot_one_cuspRootOrder_one p ℤ_[p]) ℤ_[p] S₁ g -
          (Nat.card G.Δ : ℤ_[p]) := by
    apply padicInt_pow_dvd_of_algebraMap_dvd (O := G.O_N)
    rw [map_sub, map_natCast, hS₁_const g,
      show G.constFull k' S g - (Nat.card G.Δ : G.O_N) =
        ∑ δ : G.Δ, (G.constFull k' (G.act k' δ A) g - 1) by
        simp [S, Finset.sum_sub_distrib, Nat.card_eq_fintype_card]]
    exact Finset.dvd_sum fun δ _ ↦ (G.act_preserves_one_mod k' hk'_even M δ A hAc hA0 hAg).2.2 g
  have hpe_ne : ((p : ℤ_[p]) ^ e) ≠ 0 := pow_ne_zero e (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hmul_inj : Function.Injective (Algebra.lmul ℤ_[p] ℤ_[p] ((p : ℤ_[p]) ^ e)) :=
    fun _ _ hxy ↦ mul_left_cancel₀ hpe_ne hxy
  choose qc hqc using fun 𝔪 ↦ dvd_trans (pow_dvd_pow _ (Nat.le_add_left e m)) (hS_coeff 𝔪)
  choose q0 hq0 using fun c ↦ by
    have h1 := dvd_trans (pow_dvd_pow _ (Nat.le_add_left e m)) (hS_const0 c)
    have h2 : (p : ℤ_[p]) ^ e ∣ (Nat.card G.Δ : ℤ_[p]) := by
      rw [hΔ_eq, Nat.cast_mul, Nat.cast_pow]; exact dvd_mul_right _ _
    simpa using dvd_add h1 h2
  obtain ⟨S₂, hS₂⟩ := D.qexpAlg_descent k' hk'_pos 1 (Or.inl hk'_even) (Or.inl hk'_even)
    (Algebra.lmul ℤ_[p] ℤ_[p] ((p : ℤ_[p]) ^ e)) hmul_inj S₁ (qc, q0)
    (Prod.ext (funext fun 𝔪 ↦ by simpa [qExpPush, QExpansion.coeff] using hqc 𝔪)
      (funext fun c ↦ by simpa [qExpPush, QExpansion.const] using hq0 c))
  have hS₂_dia (a : NarrowRayClassGroup 1) : D.diamondAlg k' 1 ℤ_[p] a S₂ = S₂ := by
    apply D.qexpAlg_injective k' hk'_pos 1 ℤ_[p] (Or.inl hk'_even)
    have hmap : qExpPush (Algebra.lmul ℤ_[p] ℤ_[p] ((p : ℤ_[p]) ^ e))
        (D.qexpAlg k' 1 ℤ_[p] (D.diamondAlg k' 1 ℤ_[p] a S₂)) =
        qExpPush (Algebra.lmul ℤ_[p] ℤ_[p] ((p : ℤ_[p]) ^ e)) (D.qexpAlg k' 1 ℤ_[p] S₂) := by
      rw [← D.qexpAlg_mapAlg, ← D.qexpAlg_mapAlg, D.mapAlg_diamondAlg, hS₂, hS₁_dia a]
    exact Prod.ext (funext fun 𝔪 ↦ hmul_inj (congrFun (congrArg Prod.fst hmap) 𝔪))
      (funext fun c ↦ hmul_inj (congrFun (congrArg Prod.snd hmap) c))
  let uInv : ℤ_[p] := (hu_unit.unit⁻¹ : ℤ_[p]ˣ)
  let V : D.AlgHMF k' 1 ℤ_[p] := D.mapAlg (Algebra.lmul ℤ_[p] ℤ_[p] uInv) S₂
  have hstep {y z : ℤ_[p]} (h1 : (p : ℤ_[p]) ^ e * y = z) (h2 : (p : ℤ_[p]) ^ M ∣ z - (Nat.card G.Δ : ℤ_[p])) :
      (p : ℤ_[p]) ^ m ∣ uInv * y - 1 := by
    have hdiv : (p : ℤ_[p]) ^ m ∣ y - (u : ℤ_[p]) := (mul_dvd_mul_iff_left hpe_ne).mp (by
      rwa [← h1, hΔ_eq, Nat.cast_mul, Nat.cast_pow, ← mul_sub, show M = e + m by omega, pow_add] at h2)
    rw [show uInv * y - 1 = uInv * (y - (u : ℤ_[p])) by
      rw [mul_sub, show uInv * (u : ℤ_[p]) = 1 from hu_unit.unit.inv_mul]]
    exact dvd_mul_of_dvd_right hdiv uInv
  refine ⟨V, fun a ↦ by dsimp only [V]; rw [← D.mapAlg_diamondAlg, hS₂_dia a], fun 𝔪 ↦ ?_,
    fun c ↦ ?_, fun g ↦ ?_⟩
  · have h1 : (p : ℤ_[p]) ^ e * (D.qexpAlg k' 1 ℤ_[p] S₂).coeff 𝔪 = (D.qexpAlg k' 1 ℤ_[p] S₁).coeff 𝔪 := by
      rw [← hS₂]; simpa [qExpPush, QExpansion.coeff] using (congrFun (congrArg Prod.fst
        (D.qexpAlg_mapAlg (Algebra.lmul ℤ_[p] ℤ_[p] ((p : ℤ_[p]) ^ e)) S₂)) 𝔪).symm
    have hdiv : (p : ℤ_[p]) ^ m ∣ (D.qexpAlg k' 1 ℤ_[p] S₂).coeff 𝔪 := (mul_dvd_mul_iff_left hpe_ne).mp (by
      have h := hS_coeff 𝔪; rwa [← h1, show M = e + m by omega, pow_add] at h)
    rw [show (D.qexpAlg k' 1 ℤ_[p] V).coeff 𝔪 = uInv * (D.qexpAlg k' 1 ℤ_[p] S₂).coeff 𝔪 by
      simpa [V, qExpPush, QExpansion.coeff] using congrFun (congrArg Prod.fst
        (D.qexpAlg_mapAlg (Algebra.lmul ℤ_[p] ℤ_[p] uInv) S₂)) 𝔪]
    exact dvd_mul_of_dvd_right hdiv uInv
  · rw [show (D.qexpAlg k' 1 ℤ_[p] V).const c = uInv * (D.qexpAlg k' 1 ℤ_[p] S₂).const c by
      simpa [V, qExpPush, QExpansion.const] using congrFun (congrArg Prod.snd
        (D.qexpAlg_mapAlg (Algebra.lmul ℤ_[p] ℤ_[p] uInv) S₂)) c]
    exact hstep (by rw [← hS₂]; simpa [qExpPush, QExpansion.const] using (congrFun (congrArg Prod.snd
      (D.qexpAlg_mapAlg (Algebra.lmul ℤ_[p] ℤ_[p] ((p : ℤ_[p]) ^ e)) S₂)) c).symm) (hS_const0 c)
  · rw [show D.constAlg k' 1 ℤ_[p] 1 (isPrimitiveRoot_one_cuspRootOrder_one p ℤ_[p]) ℤ_[p] V g =
        uInv * D.constAlg k' 1 ℤ_[p] 1 (isPrimitiveRoot_one_cuspRootOrder_one p ℤ_[p]) ℤ_[p] S₂ g from
      D.constAlg_mapAlg (isPrimitiveRoot_one_cuspRootOrder_one p ℤ_[p])
        (f := Algebra.lmul ℤ_[p] ℤ_[p] uInv) S₂ g]
    exact hstep (by rw [← hS₂]; exact (D.constAlg_mapAlg (isPrimitiveRoot_one_cuspRootOrder_one p ℤ_[p])
      (f := Algebra.lmul ℤ_[p] ℤ_[p] ((p : ℤ_[p]) ^ e)) S₂ g).symm) (hS_constg g)

/-- Multiplying a `q`-expansion `W` (over `E` containing `R`, with `W.coeff 𝔪 ∈ R` and
`p^d • W.const c ∈ R`) by a `q`-expansion `V` over `ℤ_[p]` with `V ≡ 1 (mod p^(m+d))` gives
non-constant coefficients in `R` congruent to `W.coeff` mod `p^m`. -/
theorem qExp_mul_hasseLift_coeffModEq {R E : Type} [CommRing R] [CommRing E]
    [Algebra ℤ_[p] R] [Algebra ℤ_[p] E] (ι : R →+* E)
    (hι : ∀ a : ℤ_[p], ι (algebraMap ℤ_[p] R a) = algebraMap ℤ_[p] E a)
    {m d : ℕ} {W : QExpansion F E} {wR : (Ideal (𝓞 F))⁰ → R} {w0R : NarrowClassGroup F → R}
    (hwR : ∀ 𝔪, ι (wR 𝔪) = W.coeff 𝔪) (hw0R : ∀ c, ι (w0R c) = (p : E) ^ d * W.const c)
    {V : QExpansion F ℤ_[p]} (hVc : ∀ 𝔪, (p : ℤ_[p]) ^ (m + d) ∣ V.coeff 𝔪)
    (hV0 : ∀ c, (p : ℤ_[p]) ^ (m + d) ∣ V.const c - 1) :
    ∃ qR : (Ideal (𝓞 F))⁰ → R,
      (∀ 𝔪, ι (qR 𝔪) = (QExpansion.mul P W (QExpansion.map (algebraMap ℤ_[p] E) V)).coeff 𝔪) ∧
      ∀ 𝔪, qR 𝔪 - wR 𝔪 ∈ Ideal.span {(p : R) ^ m} := by
  choose vc hvc using hVc; choose v0 hv0 using hV0
  let qR : (Ideal (𝓞 F))⁰ → R := fun 𝔪 ↦ let c := posGeneratorClass 𝔪; let b := posGenerator P 𝔪
    w0R c * algebraMap ℤ_[p] R ((p : ℤ_[p]) ^ m * vc 𝔪) +
      wR 𝔪 * (1 + algebraMap ℤ_[p] R ((p : ℤ_[p]) ^ (m + d) * v0 c)) +
      ∑ b₁ ∈ posSplits P 𝔪, wR (idealOfPosElem P c b₁) *
        algebraMap ℤ_[p] R ((p : ℤ_[p]) ^ (m + d) * vc (idealOfPosElem P c (b - b₁)))
  refine ⟨qR, fun 𝔪 ↦ ?_, fun 𝔪 ↦ ?_⟩
  · have hV1 (𝔪' : (Ideal (𝓞 F))⁰) :
        (QExpansion.map (algebraMap ℤ_[p] E) V).coeff 𝔪' = (p : E) ^ (m + d) * algebraMap ℤ_[p] E (vc 𝔪') := by
      change algebraMap ℤ_[p] E (V.coeff 𝔪') = _; rw [hvc 𝔪', map_mul, map_pow, map_natCast]
    have hV2 (c : NarrowClassGroup F) :
        (QExpansion.map (algebraMap ℤ_[p] E) V).const c = 1 + (p : E) ^ (m + d) * algebraMap ℤ_[p] E (v0 c) := by
      change algebraMap ℤ_[p] E (V.const c) = _
      rw [show V.const c = 1 + (p : ℤ_[p]) ^ (m + d) * v0 c by linear_combination hv0 c,
        map_add, map_one, map_mul, map_pow, map_natCast]
    change ι (qR 𝔪) = W.const (posGeneratorClass 𝔪) * (QExpansion.map (algebraMap ℤ_[p] E) V).coeff 𝔪 +
      W.coeff 𝔪 * (QExpansion.map (algebraMap ℤ_[p] E) V).const (posGeneratorClass 𝔪) +
      ∑ b₁ ∈ posSplits P 𝔪, W.coeff (idealOfPosElem P (posGeneratorClass 𝔪) b₁) *
        (QExpansion.map (algebraMap ℤ_[p] E) V).coeff
          (idealOfPosElem P (posGeneratorClass 𝔪) (posGenerator P 𝔪 - b₁))
    simp only [qR, map_add, map_mul, map_one, map_sum, hι, hwR, hw0R, hV1, hV2, map_pow, map_natCast]
    rw [mul_assoc ((p : E) ^ d), mul_left_comm ((p : E) ^ d), ← mul_assoc ((p : E) ^ d),
      ← pow_add, add_comm d m]
  · rw [Ideal.mem_span_singleton]
    have h1 (x : ℤ_[p]) : (p : R) ^ m ∣ algebraMap ℤ_[p] R ((p : ℤ_[p]) ^ m * x) := by
      rw [map_mul, map_pow, map_natCast]; exact dvd_mul_right _ _
    have h2 (x : ℤ_[p]) : (p : R) ^ m ∣ algebraMap ℤ_[p] R ((p : ℤ_[p]) ^ (m + d) * x) := by
      rw [map_mul, map_pow, map_natCast, pow_add, mul_assoc]; exact dvd_mul_right _ _
    rw [show qR 𝔪 - wR 𝔪 = w0R (posGeneratorClass 𝔪) * algebraMap ℤ_[p] R ((p : ℤ_[p]) ^ m * vc 𝔪) +
        wR 𝔪 * algebraMap ℤ_[p] R ((p : ℤ_[p]) ^ (m + d) * v0 (posGeneratorClass 𝔪)) +
        ∑ b₁ ∈ posSplits P 𝔪, wR (idealOfPosElem P (posGeneratorClass 𝔪) b₁) *
          algebraMap ℤ_[p] R ((p : ℤ_[p]) ^ (m + d) *
            vc (idealOfPosElem P (posGeneratorClass 𝔪) (posGenerator P 𝔪 - b₁))) by dsimp only [qR]; ring]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right (h1 _) _) (dvd_mul_of_dvd_right (h2 _) _))
      (Finset.dvd_sum fun _ _ ↦ dvd_mul_of_dvd_right (h2 _) _)

end HasseLift

end Lib.HilbertModularForms.Silliman
