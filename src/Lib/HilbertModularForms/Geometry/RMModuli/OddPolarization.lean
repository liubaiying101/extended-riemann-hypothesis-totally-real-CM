module

public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TauCeti.NumberTheory.NumberField.TotallyPositive
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Odd prime-to-`2p` polarizations, auxiliary level `m`, and connected components `M_P(m, ζ)`

This file sets up the arithmetic parameters for non-CM Hilbert–Blumenthal RM theta moduli over
`ℤ_{(p)}[ζ_m]` uniformly for all primes `p` (including `p = 2` and `p ∣ d_F`):

1. Weak-approximation choice of a totally positive element `e ∈ P⁺` whose polarization index
   ideal `e · P⁻¹ ⊆ 𝓞_F` has odd, prime-to-`2p` absolute norm `d = N(e · P⁻¹)`.
2. Odd auxiliary level `m ≥ 3` coprime to `2 p d N(𝔫)` satisfying Silliman Lemma 5.10 (containing
   a prime factor `q > 2 [F : ℚ]`, forcing `N_{F/ℚ}(u) = 1` for all units `u ≡ 1 (mod m)`).
3. Odd Riemann degree `r ∈ {3, 5}` coprime to `2 p`.
4. Symplectic Weil-pairing determinants `ζ` indexing the `|(𝓞_F / m 𝓞_F)ˣ|` geometric connected
   components `M_P(m, ζ)` (Deligne–Ribet 1980 §4, Audit A Blocker 4).
-/

@[expose] public section

noncomputable section

open NumberField FractionalIdeal
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.RMModuli

variable {F : Type*} [Field F] [NumberField F]

/-- The integral ideal `e · P⁻¹ ∩ 𝓞_F` measuring the index of the `e`-polarization on `P`.
When `e ∈ P`, its image in `F` equals the fractional ideal `e · P⁻¹ ⊆ 𝓞_F`. -/
def polIndexIdeal (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) : Ideal (𝓞 F) :=
  ((FractionalIdeal.spanSingleton (𝓞 F)⁰ e * (P⁻¹ : FractionalIdeal (𝓞 F)⁰ F) :
      FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).comap (Algebra.linearMap (𝓞 F) F)

/-- The polarization degree parameter `d = N(e · P⁻¹) ∈ ℕ` (the polarization isogeny has
degree `d²`). -/
def polDegree (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) : ℕ :=
  Ideal.absNorm (polIndexIdeal P e)

/-- A valid odd prime-to-`2p` polarization element `e ∈ P⁺`: `e` lies in `P`, is totally
positive, and the index ideal `e · P⁻¹` has norm coprime to `2 * p`. -/
def IsOddPolChoice (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (p : ℕ) (e : F) : Prop :=
  e ∈ (P : FractionalIdeal (𝓞 F)⁰ F) ∧
    NumberField.IsTotallyPositive e ∧
    Nat.Coprime (polDegree P e) (2 * p)

/-- An admissible odd auxiliary level `m ≥ 3` for `(F, p, d, 𝔫)` (Silliman Lemma 5.10):
`m ≥ 3` is odd, coprime to `2 * p * d * N(𝔫)`, and divisible by a prime `q > 2 [F : ℚ]`. -/
def IsAdmissibleAuxLevel (F : Type*) [Field F] [NumberField F]
    (p d : ℕ) (𝔫 : Ideal (𝓞 F)) (m : ℕ) : Prop :=
  3 ≤ m ∧ Odd m ∧ Nat.Coprime m (2 * p * d * Ideal.absNorm 𝔫) ∧
    ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ 2 * Module.finrank ℚ F < q

/-- Index set `(𝓞_F / m 𝓞_F)ˣ` parametrizing the geometric connected components `M_P(m, ζ)` of
`M_P(m)` over `ℤ_{(p)}[ζ_m]` (Deligne–Ribet 1980, §4; Audit A Blocker 4). -/
abbrev ComponentIndex (F : Type*) [Field F] [NumberField F] (m : ℕ) : Type _ :=
  (𝓞 F ⧸ Ideal.span {(m : 𝓞 F)})ˣ

/-- A symplectic Weil-pairing determinant datum `ζ` for level `m` over a coefficient ring `R`:
a primitive `m`-th root of unity `zeta ∈ R` together with the component index
`weilScale ∈ (𝓞_F / m 𝓞_F)ˣ` corresponding to `Hom_{𝓞_F}(P, 𝔡⁻¹) ⊗ μ_m`. -/
structure SymplecticDeterminant (F : Type*) [Field F] [NumberField F]
    (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (m : ℕ) (R : Type*) [CommRing R] where
  /-- Fixed primitive `m`-th root of unity in the base ring `R`. -/
  zeta : R
  /-- Witness that `zeta` is a primitive `m`-th root of unity. -/
  isPrimitiveRoot : IsPrimitiveRoot zeta m
  /-- Component selector in `(𝓞_F / m 𝓞_F)ˣ` indexing `M_P(m, ζ)`. -/
  weilScale : ComponentIndex F m

/-- Bundled arithmetic parameters `(P, p, 𝔫, e, m, r)` for a connected component of the RM theta
moduli problem, valid for all primes `p` including `p = 2` and `p ∣ d_F`. -/
structure RMModuliSetup (F : Type*) [Field F] [NumberField F] where
  /-- Polarization fractional ideal `P`. -/
  pol : (FractionalIdeal (𝓞 F)⁰ F)ˣ
  /-- Residual characteristic prime `p` (arbitrary, including `p = 2` and `p ∣ d_F`). -/
  p : ℕ
  /-- Primality of `p`. -/
  hp : p.Prime
  /-- Target level ideal `𝔫 ⊆ 𝓞_F`. -/
  levelIdeal : Ideal (𝓞 F)
  /-- Nonvanishing of `𝔫`. -/
  levelIdeal_ne_bot : levelIdeal ≠ ⊥
  /-- Chosen totally positive element `e ∈ P⁺` of odd prime-to-`2p` polarization degree. -/
  e : F
  /-- Odd prime-to-`2p` polarization condition for `e`. -/
  he : IsOddPolChoice pol p e
  /-- Chosen auxiliary level `m ≥ 3`. -/
  m : ℕ
  /-- Admissibility of `m` (Silliman Lemma 5.10). -/
  hm : IsAdmissibleAuxLevel F p (polDegree pol e) levelIdeal m
  /-- Odd Riemann degree `r ∈ {3, 5}` coprime to `2 * p`. -/
  r : ℕ
  /-- `r ∈ {3, 5}` and `gcd(r, 2p) = 1`. -/
  hr : (r = 3 ∨ r = 5) ∧ Nat.Coprime r (2 * p)

/-! ### Arithmetic existence and coprimality lemmas -/

/-- A totally positive element of a totally real number field is nonzero. -/
theorem ne_zero_of_isTotallyPositive [NumberField.IsTotallyReal F] {e : F}
    (he : NumberField.IsTotallyPositive e) : e ≠ 0 := by
  rintro rfl
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have hpos := (NumberField.isTotallyPositive_iff.mp he) w (NumberField.IsTotallyReal.isReal w)
  rw [map_zero] at hpos
  exact lt_irrefl 0 hpos

/-- For nonzero `e ∈ P`, the polarization index ideal `e · P⁻¹ ∩ 𝓞_F` is nonzero. -/
theorem polIndexIdeal_ne_bot_of_mem_ne_zero (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {e : F}
    (he : e ∈ (P : FractionalIdeal (𝓞 F)⁰ F)) (he0 : e ≠ 0) :
    polIndexIdeal P e ≠ ⊥ := by
  have hPinv0 : (P⁻¹ : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := by simp
  obtain ⟨y, hy, hy0⟩ : ∃ y ∈ (P⁻¹ : FractionalIdeal (𝓞 F)⁰ F), y ≠ 0 := by
    by_contra! h
    exact hPinv0 (FractionalIdeal.eq_zero_iff.mpr h)
  have hmul : (P : FractionalIdeal (𝓞 F)⁰ F) * (P⁻¹ : FractionalIdeal (𝓞 F)⁰ F) = 1 := by
    rw [← Units.val_inv_eq_inv_val, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hey_mem : e * y ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
    hmul ▸ FractionalIdeal.mul_mem_mul he hy
  obtain ⟨x, hx⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hey_mem
  have hx0 : x ≠ 0 := by
    intro h0
    apply mul_ne_zero he0 hy0
    rw [← hx, h0, map_zero]
  have hx_mem : x ∈ polIndexIdeal P e := by
    change Algebra.linearMap (𝓞 F) F x ∈
      (FractionalIdeal.spanSingleton (𝓞 F)⁰ e * (P⁻¹ : FractionalIdeal (𝓞 F)⁰ F) :
        FractionalIdeal (𝓞 F)⁰ F)
    rw [Algebra.linearMap_apply, hx]
    exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ e) hy
  intro hbot
  exact hx0 ((Submodule.eq_bot_iff _).mp hbot x hx_mem)

/-- An odd prime-to-`2p` polarization choice has odd polarization degree `d`. -/
theorem odd_polDegree_of_isOddPolChoice {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p : ℕ} {e : F}
    (he : IsOddPolChoice P p e) : Odd (polDegree P e) :=
  Nat.coprime_two_right.mp (Nat.Coprime.coprime_mul_right_right he.2.2)

/-- An odd prime-to-`2p` polarization choice has polarization degree coprime to `p`. -/
theorem coprime_polDegree_of_isOddPolChoice {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p : ℕ} {e : F}
    (he : IsOddPolChoice P p e) : Nat.Coprime (polDegree P e) p :=
  Nat.Coprime.coprime_mul_left_right he.2.2

private lemma coprime_absNorm_of_isCoprime_span {I : Ideal (𝓞 F)} {n : ℕ} (hn : n ≠ 0)
    (hcop : IsCoprime I (Ideal.span {(n : 𝓞 F)})) :
    Nat.Coprime (Ideal.absNorm I) n := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hne
  obtain ⟨Q, hQmax, hQunder, hQI⟩ :=
    Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hq I (dvd_trans hqdvd (Nat.gcd_dvd_left _ _))
  have hq_mem : (q : 𝓞 F) ∈ Q := by
    have : (q : ℤ) ∈ Q.under ℤ := by rw [hQunder]; exact Ideal.subset_span rfl
    simpa [Ideal.mem_comap] using this
  have hn_mem : (n : 𝓞 F) ∈ Q := by
    obtain ⟨k, rfl⟩ := dvd_trans hqdvd (Nat.gcd_dvd_right _ _)
    rw [Nat.cast_mul]
    exact Q.mul_mem_right _ hq_mem
  have hsup : I ⊔ Ideal.span {(n : 𝓞 F)} ≤ Q :=
    sup_le (Ideal.dvd_iff_le.mp hQI) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hn_mem))
  rw [Ideal.isCoprime_iff_sup_eq.mp hcop] at hsup
  exact hQmax.ne_top (top_le_iff.mp hsup)

/-- Weak approximation: for every fractional ideal `P` and every prime `p` (including `p = 2`
and `p ∣ d_F`), there exists `e ∈ P⁺` with `gcd(N(e · P⁻¹), 2p) = 1`. -/
theorem exists_oddPolChoice [NumberField.IsTotallyReal F]
    (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (p : ℕ) (hp : p.Prime) :
    ∃ e : F, IsOddPolChoice P p e := by
  let 𝔪 : Ideal (𝓞 F) := Ideal.span {((2 * p : ℕ) : 𝓞 F)}
  have h2p_ne : 2 * p ≠ 0 := mul_ne_zero two_ne_zero hp.ne_zero
  have h𝔪 : 𝔪 ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr h2p_ne
  obtain ⟨I, hI_class, hI_cop⟩ :=
    ClassGroup.exists_mk0_eq_and_isCoprime (ClassGroup.mk F P⁻¹) h𝔪
  have hI_eq := congrArg (ClassGroup.equiv F) hI_class
  rw [ClassGroup.equiv_mk0, ClassGroup.equiv_mk, QuotientGroup.mk'_eq_mk'] at hI_eq
  obtain ⟨U, hU_mem, hU_eq⟩ := hI_eq
  rw [MonoidHom.mem_range] at hU_mem
  obtain ⟨x, rfl⟩ := hU_mem
  have h1 : (I : FractionalIdeal (𝓞 F)⁰ F) * FractionalIdeal.spanSingleton (𝓞 F)⁰ (x : F) =
      (P⁻¹ : FractionalIdeal (𝓞 F)⁰ F) := by
    have h1' := congrArg (fun Z : (FractionalIdeal (𝓞 F)⁰ F)ˣ =>
      (Z : FractionalIdeal (𝓞 F)⁰ F)) hU_eq
    simpa [coe_toPrincipalIdeal] using h1'
  have hx0_eq : spanSingleton (𝓞 F)⁰ (x⁻¹ : F) * (P⁻¹ : FractionalIdeal (𝓞 F)⁰ F) =
      (I : Ideal (𝓞 F)) := by
    rw [← h1, mul_left_comm, ← map_mul (spanSingleton (𝓞 F)⁰), inv_mul_cancel₀ x.ne_zero,
      map_one, mul_one]
  have hPmul : (P : FractionalIdeal (𝓞 F)⁰ F) * (P⁻¹ : FractionalIdeal (𝓞 F)⁰ F) = 1 := by
    rw [← Units.val_inv_eq_inv_val, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hx0_mem : (x⁻¹ : F) ∈ (P : FractionalIdeal (𝓞 F)⁰ F) := by
    have hle : spanSingleton (𝓞 F)⁰ (x⁻¹ : F) ≤ (P : FractionalIdeal (𝓞 F)⁰ F) := by
      have hsub : (spanSingleton (𝓞 F)⁰ (x⁻¹ : F) * (P⁻¹ : FractionalIdeal (𝓞 F)⁰ F)) *
          (P : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 * (P : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [hx0_eq]; gcongr; exact coeIdeal_le_one
      simpa [mul_assoc, mul_comm (P⁻¹ : FractionalIdeal (𝓞 F)⁰ F), hPmul] using hsub
    exact hle (mem_spanSingleton_self _ _)
  let d : 𝓞 F := P.val.den
  have hd_ne : d ≠ 0 := nonZeroDivisors.coe_ne_zero P.val.den
  have hden : spanSingleton (𝓞 F)⁰ (algebraMap (𝓞 F) F d) *
      (P : FractionalIdeal (𝓞 F)⁰ F) = P.val.num := P.val.den_mul_self_eq_num'
  let d2 : 𝓞 F := d ^ 2
  have hd2_pos : NumberField.IsTotallyPositive (algebraMap (𝓞 F) F d2) := by
    simpa [d2] using NumberField.isTotallyPositive_sq (K := F) (RingOfIntegers.coe_ne_zero_iff.mpr hd_ne)
  let 𝔞 : Ideal (𝓞 F) := Ideal.span {d} * P.val.num
  have h𝔞_ne : 𝔞 ≠ ⊥ := mul_ne_zero (by simpa [Ideal.zero_eq_bot] using hd_ne)
    (by rw [ne_eq, num_eq_zero_iff]; exact P.ne_zero)
  have h𝔞_coe : (𝔞 : FractionalIdeal (𝓞 F)⁰ F) =
      spanSingleton (𝓞 F)⁰ (algebraMap (𝓞 F) F d2) * (P : FractionalIdeal (𝓞 F)⁰ F) := by
    simp only [𝔞, d2, sq, map_mul, coeIdeal_mul, coeIdeal_span_singleton, ← hden, mul_assoc]
  have ha_mem_coe : algebraMap (𝓞 F) F d2 * (x⁻¹ : F) ∈ (𝔞 : FractionalIdeal (𝓞 F)⁰ F) :=
    h𝔞_coe ▸ mul_mem_mul (mem_spanSingleton_self _ _) hx0_mem
  obtain ⟨a, ha𝔞, ha_eq⟩ := (mem_coeIdeal (𝓞 F)⁰).mp ha_mem_coe
  have hspan_a : Ideal.span {a} = (I : Ideal (𝓞 F)) * 𝔞 := by
    apply coeIdeal_injective (K := F)
    simp only [coeIdeal_span_singleton, coeIdeal_mul]
    rw [ha_eq, h𝔞_coe, ← hx0_eq, map_mul (spanSingleton (𝓞 F)⁰)]
    have hmul : spanSingleton (𝓞 F)⁰ (algebraMap (𝓞 F) F d2) * spanSingleton (𝓞 F)⁰ (x⁻¹ : F) =
        (spanSingleton (𝓞 F)⁰ (algebraMap (𝓞 F) F d2) * spanSingleton (𝓞 F)⁰ (x⁻¹ : F)) *
          ((P : FractionalIdeal (𝓞 F)⁰ F) * (P⁻¹ : FractionalIdeal (𝓞 F)⁰ F)) := by
      rw [hPmul, mul_one]
    rw [hmul]; ring
  obtain ⟨b, _, hba, hbpos⟩ :=
    NumberField.exists_isTotallyPositive_sub_mem (H := 𝔪 * 𝔞) (mul_ne_zero h𝔪 h𝔞_ne) a
  have hb𝔞 : b ∈ 𝔞 := by simpa using 𝔞.add_mem (Ideal.mul_le_right hba) ha𝔞
  obtain ⟨I', hI'⟩ := Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hb𝔞))
  have hI'_eq : Ideal.span {b} = I' * 𝔞 := by rw [hI', mul_comm]
  have hI'_cop : IsCoprime I' 𝔪 := by
    rw [Ideal.isCoprime_iff_sup_eq]
    have ha_in : a ∈ (I' ⊔ 𝔪) * 𝔞 := by
      rw [show a = b - (b - a) by ring, Ideal.sup_mul]
      exact Submodule.sub_mem _ (Ideal.mem_sup_left (hI'_eq ▸ Ideal.subset_span rfl))
        (Ideal.mem_sup_right hba)
    have hle_mul : (I : Ideal (𝓞 F)) * 𝔞 ≤ (I' ⊔ 𝔪) * 𝔞 :=
      hspan_a ▸ Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha_in)
    have hle : (I : Ideal (𝓞 F)) ≤ I' ⊔ 𝔪 := by
      rw [← coeIdeal_le_coeIdeal F] at hle_mul ⊢
      simp only [coeIdeal_mul] at hle_mul
      exact le_of_mul_le_mul_right hle_mul (pos_iff_ne_zero.mpr (coeIdeal_ne_zero.mpr h𝔞_ne))
    exact top_le_iff.mp ((Ideal.isCoprime_iff_sup_eq.mp hI_cop).symm.trans_le (sup_le hle le_sup_right))
  refine ⟨(algebraMap (𝓞 F) F d2)⁻¹ * (b : F), ?_, hd2_pos.inv.mul hbpos, ?_⟩
  · have hd2_f0 : algebraMap (𝓞 F) F d2 ≠ 0 :=
      RingOfIntegers.coe_ne_zero_iff.mpr (pow_ne_zero 2 hd_ne)
    have hb_coe : (b : F) ∈ spanSingleton (𝓞 F)⁰ (algebraMap (𝓞 F) F d2) *
        (P : FractionalIdeal (𝓞 F)⁰ F) := h𝔞_coe ▸ (mem_coeIdeal (𝓞 F)⁰).mpr ⟨b, hb𝔞, rfl⟩
    have hle : spanSingleton (𝓞 F)⁰ ((algebraMap (𝓞 F) F d2)⁻¹ * (b : F)) ≤
        (P : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [map_mul]
      calc spanSingleton (𝓞 F)⁰ (algebraMap (𝓞 F) F d2)⁻¹ * spanSingleton (𝓞 F)⁰ (b : F)
          ≤ spanSingleton (𝓞 F)⁰ (algebraMap (𝓞 F) F d2)⁻¹ *
              (spanSingleton (𝓞 F)⁰ (algebraMap (𝓞 F) F d2) * (P : FractionalIdeal (𝓞 F)⁰ F)) := by
            gcongr; rw [← h𝔞_coe, ← coeIdeal_span_singleton, coeIdeal_le_coeIdeal]
            exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hb𝔞)
        _ = (P : FractionalIdeal (𝓞 F)⁰ F) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hd2_f0, map_one, one_mul]
    exact hle (mem_spanSingleton_self _ _)
  · have hpol_coe : spanSingleton (𝓞 F)⁰ ((algebraMap (𝓞 F) F d2)⁻¹ * (b : F)) *
        (P⁻¹ : FractionalIdeal (𝓞 F)⁰ F) = (I' : FractionalIdeal (𝓞 F)⁰ F) := by
      have hb_span : spanSingleton (𝓞 F)⁰ (b : F) =
          (I' : FractionalIdeal (𝓞 F)⁰ F) * (𝔞 : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [← coeIdeal_span_singleton, hI'_eq, coeIdeal_mul]
      have h𝔞_inv : spanSingleton (𝓞 F)⁰ (algebraMap (𝓞 F) F d2)⁻¹ *
          (P⁻¹ : FractionalIdeal (𝓞 F)⁰ F) = (𝔞 : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
        rw [h𝔞_coe, mul_inv, spanSingleton_inv]
      rw [map_mul, mul_comm (spanSingleton _ (algebraMap (𝓞 F) F d2)⁻¹), mul_assoc, h𝔞_inv,
        hb_span, mul_assoc, mul_inv_cancel₀ (coeIdeal_ne_zero.mpr h𝔞_ne), mul_one]
    have hpol : polIndexIdeal P ((algebraMap (𝓞 F) F d2)⁻¹ * (b : F)) = I' := by
      ext z
      change Algebra.linearMap (𝓞 F) F z ∈
        (spanSingleton (𝓞 F)⁰ ((algebraMap (𝓞 F) F d2)⁻¹ * (b : F)) *
          (P⁻¹ : FractionalIdeal (𝓞 F)⁰ F) : FractionalIdeal (𝓞 F)⁰ F) ↔ z ∈ I'
      rw [hpol_coe, Algebra.linearMap_apply, mem_coeIdeal]
      exact ⟨fun ⟨w, hw, heq⟩ => (IsFractionRing.injective (𝓞 F) F heq) ▸ hw,
        fun hz => ⟨z, hz, rfl⟩⟩
    rw [polDegree, hpol]
    exact coprime_absNorm_of_isCoprime_span h2p_ne hI'_cop

/-- Existence of an admissible odd auxiliary level `m ≥ 3` coprime to `2 p d N(𝔫)` and
divisible by a prime `q > 2 [F : ℚ]` (Silliman Lemma 5.10). -/
theorem exists_admissibleAuxLevel (p d : ℕ) (hp : p.Prime) (hd : d ≠ 0)
    (𝔫 : Ideal (𝓞 F)) (h𝔫 : 𝔫 ≠ ⊥) :
    ∃ m : ℕ, IsAdmissibleAuxLevel F p d 𝔫 m := by
  obtain ⟨q, hqge, hq⟩ :=
    Nat.exists_infinite_primes (max 3 (max (2 * Module.finrank ℚ F + 1)
      (2 * p * d * Ideal.absNorm 𝔫 + 1)))
  have hq3 : 3 ≤ q := le_trans (le_max_left _ _) hqge
  have hq_rk : 2 * Module.finrank ℚ F < q :=
    Nat.lt_of_succ_le (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hqge)
  have hq_bd : 2 * p * d * Ideal.absNorm 𝔫 < q :=
    Nat.lt_of_succ_le (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hqge)
  have hnorm_pos : 0 < 2 * p * d * Ideal.absNorm 𝔫 := by
    have h𝔫0 : Ideal.absNorm 𝔫 ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr h𝔫
    positivity [hp.pos]
  refine ⟨q, hq3, ?_, ?_, q, hq, dvd_refl q, hq_rk⟩
  · exact (hq.eq_two_or_odd'.resolve_left (by omega))
  · exact hq.coprime_iff_not_dvd.mpr (fun hdvd => absurd (Nat.le_of_dvd hnorm_pos hdvd) (by omega))

/-- For `m ≥ 3`, every global unit `u ∈ (𝓞_F)ˣ` congruent to `1` modulo `m` has norm `1`.
In particular, every cusp at principal level `m` is `k`-admissible for all `k ∈ ℤ`. -/
theorem norm_eq_one_of_sub_one_mem_span {m : ℕ} (hm : 3 ≤ m) (u : (𝓞 F)ˣ)
    (hu : (u : 𝓞 F) - 1 ∈ Ideal.span {(m : 𝓞 F)}) :
    Algebra.norm ℤ (u : 𝓞 F) = 1 := by
  rcases Int.isUnit_iff.mp (u.isUnit.map (Algebra.norm ℤ)) with h | h
  · exact h
  · exfalso
    rw [Ideal.mem_span_singleton] at hu
    obtain ⟨y, hy⟩ := hu
    have hu_eq : (u : 𝓞 F) = 1 + (m : ℤ) • y := by
      have : (u : 𝓞 F) = 1 + (m : 𝓞 F) * y := eq_add_of_sub_eq' hy
      simpa [zsmul_eq_mul] using this
    let b := Module.Free.chooseBasis ℤ (𝓞 F)
    let _ := Classical.decEq (Module.Free.ChooseBasisIndex ℤ (𝓞 F))
    let f : ℤ →+* ZMod m := Int.castRingHom (ZMod m)
    have hnorm : f (Algebra.norm ℤ (u : 𝓞 F)) = 1 := by
      rw [Algebra.norm_eq_matrix_det b, f.map_det, hu_eq, map_add, map_one, map_zsmul]
      have hmat : f.mapMatrix (1 + (m : ℤ) • Algebra.leftMulMatrix b y) = 1 := by
        ext i j
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply,
          Matrix.smul_apply, smul_eq_mul, map_add, map_mul, map_natCast,
          ZMod.natCast_self, zero_mul, add_zero]
        by_cases hij : i = j
        · subst hij; simp [f]
        · simp [f, hij]
      rw [hmat, Matrix.det_one]
    rw [h, map_neg, map_one] at hnorm
    have h2 : ((2 : ℕ) : ZMod m) = 0 := by
      have : (-1 : ZMod m) + 1 = 1 + 1 := congrArg (· + 1) hnorm
      simpa [show (1 : ZMod m) + 1 = ((2 : ℕ) : ZMod m) by norm_num] using this.symm
    have hdvd : m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 m).mp h2
    exact absurd (Nat.le_of_dvd (by norm_num) hdvd) (by omega)

/-- For every prime `p` (including `p = 2` and `p = 3`), there exists an odd Riemann degree
`r ∈ {3, 5}` coprime to `2 * p`. -/
theorem exists_odd_riemann_degree (p : ℕ) (hp : p.Prime) :
    ∃ r : ℕ, (r = 3 ∨ r = 5) ∧ Nat.Coprime r (2 * p) := by
  by_cases hp3 : p = 3
  · subst hp3; exact ⟨5, Or.inr rfl, by decide⟩
  · refine ⟨3, Or.inl rfl, Nat.Coprime.mul_right (by decide) ?_⟩
    exact (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr fun h =>
      hp3 ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h).symm

/-- For every nonzero `m`, the connected-component index set `(𝓞_F / m 𝓞_F)ˣ` is finite. -/
theorem finite_componentIndex {m : ℕ} (hm : m ≠ 0) : Finite (ComponentIndex F m) := by
  have hne : Ideal.span {(m : 𝓞 F)} ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr hm
  have : Finite (𝓞 F ⧸ Ideal.span {(m : 𝓞 F)}) :=
    Ring.HasFiniteQuotients.finiteQuotient hne
  infer_instance

/-- Every `(P, p, 𝔫)` admits a complete `RMModuliSetup` with odd prime-to-`2p` polarization,
admissible auxiliary level `m`, and odd Riemann degree `r ∈ {3, 5}`. -/
theorem nonempty_rmModuliSetup [NumberField.IsTotallyReal F]
    (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (p : ℕ) (hp : p.Prime)
    (𝔫 : Ideal (𝓞 F)) (h𝔫 : 𝔫 ≠ ⊥) :
    Nonempty (RMModuliSetup F) := by
  obtain ⟨e, he⟩ := exists_oddPolChoice P p hp
  have hd0 : polDegree P e ≠ 0 :=
    Ideal.absNorm_eq_zero_iff.not.mpr
      (polIndexIdeal_ne_bot_of_mem_ne_zero P he.1 (ne_zero_of_isTotallyPositive he.2.1))
  obtain ⟨m, hm⟩ := exists_admissibleAuxLevel p (polDegree P e) hp hd0 𝔫 h𝔫
  obtain ⟨r, hr⟩ := exists_odd_riemann_degree p hp
  exact ⟨⟨P, p, hp, 𝔫, h𝔫, e, he, m, hm, r, hr⟩⟩

end Lib.HilbertModularForms.Geometry.RMModuli
