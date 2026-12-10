module

public import Lib.HilbertGalois.Rational.TwistedBergman
import Lib.HilbertModularForms.FiniteDim.FiniteDimensional
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import TauCeti.NumberTheory.NumberField.Global.RayClass.Rat

/-!
# Explicit `g = 1` hyperbolic orbital matching (Saito 1975, Ch. II)

Matches the `g = 1` hyperbolic twisted orbital terms between
`Tr(σ ∘ U_{𝔭₁}^{2m+1} · ∏_{w ∈ S} T_w | S_k(GL₂ / K_d, 𝔫_d, ψ ∘ N))` and
`Tr(U_ℓ^{2m+1} · b(S) | S_k(GL₂ / ℚ, 𝔫, ψ))`, where `b(S)` is the Saito–Shintani base-change
Hecke operator (`T_w ↦ T_q` at split/ramified `w ∣ q`, `T_w ↦ T_q² - 2 q^{k-1} S(q)` at inert
`w ∣ q`). At every inert prime `w ∣ q`, the `-q^{k-1} S(q)` term in `T(q²) - q^{k-1} S(q)` cancels
all non-norm pairs `(q a₀, q b₀)` identically via `hypCharWeight_mul_coprime`.
-/

@[expose] public section

noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.Rational

/-! ### Base-change Hecke operator `b(S)` and rational trace on `S_k(GL₂/ℚ, 𝔫, ψ)` -/

/-- The diamond operator `S(v)` at a prime `v` of `𝓞 ℚ` (`0` if `v ∣ 𝔫`). -/
def diamondOpOfPrime (𝔫 : (Ideal (𝓞 ℚ))⁰) (v : HeightOneSpectrum (𝓞 ℚ)) :
    AdelicFn ℚ →ₗ[ℂ] AdelicFn ℚ :=
  open Classical in
  if h : FractionalIdeal.mk0 ℚ (primeIdeal0 v) ∈ idealsPrimeTo (narrowRayModulus 𝔫) then
    diamond 𝔫 ⟨FractionalIdeal.mk0 ℚ (primeIdeal0 v), h⟩
  else 0

/-- Saito–Shintani local base-change Hecke operator `b_w` on `AdelicFn ℚ`: `T_q` at split/ramified
`w ∣ q` (`N w = q`), and `T_q² - 2 q^{k-1} S(q)` at inert `w ∣ q` (`N w = q²`). -/
def baseChangePrimeOp (d k : ℕ) (𝔫 : (Ideal (𝓞 ℚ))⁰)
    (w : HeightOneSpectrum (𝓞 (realQuadField d))) : AdelicFn ℚ →ₗ[ℂ] AdelicFn ℚ :=
  let v := New.FinPlace.below ℚ w
  if Ideal.absNorm w.asIdeal = Ideal.absNorm v.asIdeal then
    heckeT (k : ℤ) 𝔫 (primeIdeal0 v)
  else
    (heckeT (k : ℤ) 𝔫 (primeIdeal0 v)) ^ 2 -
      (2 * ((Ideal.absNorm v.asIdeal : ℂ) ^ (k - 1))) • diamondOpOfPrime 𝔫 v

/-- Product of base-change Hecke operators `b(S) = ∏_{w ∈ S} b_w` on `AdelicFn ℚ`. -/
def baseChangeWordOp (d k : ℕ) (𝔫 : (Ideal (𝓞 ℚ))⁰)
    (S : List (HeightOneSpectrum (𝓞 (realQuadField d)))) : AdelicFn ℚ →ₗ[ℂ] AdelicFn ℚ :=
  (S.map (baseChangePrimeOp d k 𝔫)).prod

/-- Rational test operator `φ = U_ℓ^{2m+1} ∘ b(S)` on `AdelicFn ℚ`. -/
def rationalTestOp (d k m : ℕ) (𝔫 : (Ideal (𝓞 ℚ))⁰) (v_ℓ : HeightOneSpectrum (𝓞 ℚ))
    (S : List (HeightOneSpectrum (𝓞 (realQuadField d)))) : AdelicFn ℚ →ₗ[ℂ] AdelicFn ℚ :=
  ((heckeU (k : ℤ) 𝔫 (primeIdeal0 v_ℓ)) ^ (2 * m + 1)).comp (baseChangeWordOp d k 𝔫 S)

/-- Trace `Tr(U_ℓ^{2m+1} · b(S) | S_k(GL₂/ℚ, 𝔫, ψ))` on cusp forms over `ℚ`. -/
def rationalCuspTrace (d k m : ℕ) (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (v_ℓ : HeightOneSpectrum (𝓞 ℚ))
    (S : List (HeightOneSpectrum (𝓞 (realQuadField d)))) : ℂ :=
  restrictTrace (CuspFormsChar (k : ℤ) 𝔫 ψ) (rationalTestOp d k m 𝔫 v_ℓ S)

/-! ### Twisted hyperbolic and elliptic classification -/

/-- `γ ∈ GL₂(K_d)` is twisted-hyperbolic if `N_σ(γ)` has distinct eigenvalues in `K_dˣ`. -/
def IsTwistedHyperbolic (d : ℕ) (γ : GL (Fin 2) (realQuadField d)) : Prop :=
  ∃ a b : (realQuadField d)ˣ, a ≠ b ∧
    Matrix.trace (twistedNormGL2 d γ : Matrix (Fin 2) (Fin 2) (realQuadField d)) = a.1 + b.1 ∧
    (twistedNormGL2 d γ).det = a * b

/-- `γ ∈ GL₂(K_d)` is twisted-elliptic if `N_σ(γ)` is regular and not twisted-hyperbolic. -/
def IsTwistedElliptic (d : ℕ) (γ : GL (Fin 2) (realQuadField d)) : Prop :=
  IsTwistedRegular d γ ∧ ¬ IsTwistedHyperbolic d γ

/-! ### Explicit `g = 1` Hijikata–Eichler–Selberg hyperbolic sum vs twisted hyperbolic sum -/

/-- Normalized `g = 1` Eichler–Selberg hyperbolic weight `-(1/2) · min(a, b)^{k-1}`. -/
def eichlerSelbergHypWeight (k a b : ℕ) : ℂ :=
  if a = b then 0 else -(((min a b : ℕ) : ℂ) ^ (k - 1)) / 2

/-- Finite set of ordered positive integer factorizations `(a, b)` with `a * b = D` and `a ≠ b`. -/
def hypDivisorPairs (D : ℕ) : Finset (ℕ × ℕ) :=
  ((Nat.divisors D).image fun a ↦ (a, D / a)).filter fun p ↦ p.1 ≠ p.2

/-- Representatives `u ∈ {1, ..., N}` coprime to `N` with `u ≡ a (mod c)` and `u ≡ b (mod N / c)`. -/
def hypCongLifts (N a b c : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun u ↦
    Nat.Coprime u N ∧ u % c = a % c ∧ u % (N / c) = b % (N / c)

/-- Hijikata's finite-level hyperbolic character weight `c_{N, ψ}(a, b)` on `K₁(𝔫)`. -/
def hypCharWeight (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) (a b : ℕ) : ℂ :=
  let N := Ideal.absNorm 𝔫.1
  ∑ c ∈ Nat.divisors N, ∑ u ∈ hypCongLifts N a b c,
    charOnIdeal ψ (Ideal.span {(u : 𝓞 ℚ)})

/-- Classical Hijikata–Eichler–Selberg hyperbolic sum for determinant `D` on `S_k(GL₂/ℚ, 𝔫, ψ)`. -/
def eichlerSelbergHypSum (k : ℕ) (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (D : ℕ) : ℂ :=
  ∑ p ∈ hypDivisorPairs D, eichlerSelbergHypWeight k p.1 p.2 * hypCharWeight 𝔫 ψ p.1 p.2

/-- Expansion of `b(S)` into `(coeff, det)` pairs (`T_q² - 2 q^{k-1} S(q) = T(q²) - q^{k-1} S(q)`). -/
def bcDetExpansion (d k : ℕ) (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) :
    List (HeightOneSpectrum (𝓞 (realQuadField d))) → List (ℂ × ℕ)
  | [] => [(1, 1)]
  | w :: ws =>
    let v := New.FinPlace.below ℚ w
    let q := Ideal.absNorm v.asIdeal
    let rest := bcDetExpansion d k 𝔫 ψ ws
    if Ideal.absNorm w.asIdeal = q then
      rest.map fun p ↦ (p.1, p.2 * q)
    else
      rest.map (fun p ↦ (p.1, p.2 * q ^ 2)) ++
        rest.map (fun p ↦ (-p.1 * charOnIdeal ψ v.asIdeal * (q : ℂ) ^ (k - 1), p.2))

/-- Total `g = 1` Eichler–Selberg hyperbolic term in `Tr(U_ℓ^{2m+1} · b(S) | S_k(GL₂/ℚ, 𝔫, ψ))`. -/
def rationalHyperbolicTerm (d ℓ k m : ℕ) (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (S : List (HeightOneSpectrum (𝓞 (realQuadField d)))) : ℂ :=
  ((bcDetExpansion d k 𝔫 ψ S).map fun p ↦
    p.1 * eichlerSelbergHypSum k 𝔫 ψ (ℓ ^ (2 * m + 1) * p.2)).sum

/-- Total twisted hyperbolic term on `K_d = ℚ(√d)` summing over split-norm hyperbolic pairs. -/
def twistedHyperbolicTerm (d ℓ k m : ℕ) (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (S : List (HeightOneSpectrum (𝓞 (realQuadField d)))) : ℂ :=
  open Classical in
  let D := ℓ ^ (2 * m + 1) * (S.map fun w ↦ Ideal.absNorm w.asIdeal).prod
  ∑ p ∈ (hypDivisorPairs D).filter (fun ab ↦
      (∃ 𝔞 : Ideal (𝓞 (realQuadField d)), Ideal.absNorm 𝔞 = ab.1) ∧
      (∃ 𝔟 : Ideal (𝓞 (realQuadField d)), Ideal.absNorm 𝔟 = ab.2)),
    eichlerSelbergHypWeight k p.1 p.2 * hypCharWeight 𝔫 ψ p.1 p.2

/-! ### Private helpers -/

private theorem mem_hypDivisorPairs {A : ℕ} (hA : A ≠ 0) {p : ℕ × ℕ} : p ∈ hypDivisorPairs A ↔ p.1 * p.2 = A ∧ p.1 ≠ p.2 := by
  simp only [hypDivisorPairs, Finset.mem_filter, Finset.mem_image, Nat.mem_divisors]
  exact ⟨fun ⟨⟨x, ⟨hx, _⟩, h⟩, hne⟩ ↦ ⟨by rw [← congrArg Prod.fst h, ← congrArg Prod.snd h, Nat.mul_div_cancel' hx], hne⟩, fun ⟨hm, hne⟩ ↦ ⟨⟨p.1, ⟨⟨p.2, hm.symm⟩, hA⟩, by rw [← hm, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero fun h ↦ hA (by simp [h] at hm; exact hm.symm))]⟩, hne⟩⟩

private theorem narrowRayModulus_eq_ratModulus (𝔫 : (Ideal (𝓞 ℚ))⁰) : narrowRayModulus 𝔫 = ratModulus (Ideal.absNorm 𝔫.1) (Ideal.absNorm_eq_zero_iff.not.mpr (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2)) :=
  eq_ratModulus_of_infinitePart_ne_empty (Finset.ne_empty_of_mem (mem_narrowModulus_infinitePart ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩))
private theorem absNorm_span_natCast_rat (n : ℕ) : Ideal.absNorm (Ideal.span {(n : 𝓞 ℚ)}) = n := by rw [Ideal.absNorm_span_singleton, show ((n : ℕ) : 𝓞 ℚ) = algebraMap ℤ (𝓞 ℚ) n by simp, Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank, Module.finrank_self, pow_one, Int.natAbs_natCast]
private theorem absNorm_span_natCast_quad {d : ℕ} (hd : d.Prime) (n : ℕ) : Ideal.absNorm (Ideal.span {(n : 𝓞 (realQuadField d))}) = n ^ 2 := by rw [Ideal.absNorm_span_singleton, show ((n : ℕ) : 𝓞 (realQuadField d)) = algebraMap ℤ (𝓞 (realQuadField d)) n by simp, Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank, finrank_realQuadField_of_prime hd, ← Nat.cast_pow, Int.natAbs_natCast]

private theorem charOnIdeal_eq_of_absNorm_modEq (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) {I J : Ideal (𝓞 ℚ)} (hI0 : I ≠ ⊥) (hJ0 : J ≠ ⊥) (hIc : (Ideal.absNorm I).Coprime (Ideal.absNorm 𝔫.1)) (hJc : (Ideal.absNorm J).Coprime (Ideal.absNorm 𝔫.1)) (hmod : Ideal.absNorm I % Ideal.absNorm 𝔫.1 = Ideal.absNorm J % Ideal.absNorm 𝔫.1) : charOnIdeal ψ I = charOnIdeal ψ J := by
  have hN0 : Ideal.absNorm 𝔫.1 ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2)
  have hm : ∀ {K : Ideal (𝓞 ℚ)}, K ≠ ⊥ → (Ideal.absNorm K).Coprime (Ideal.absNorm 𝔫.1) → K ∈ integralIdealsPrimeTo (narrowRayModulus 𝔫) := fun hK hKc ↦ by rwa [narrowRayModulus_eq_ratModulus 𝔫, Modulus.mem_integralIdealsPrimeTo, isCoprimeTo_ratModulus_iff hK]
  have hI := hm hI0 hIc; have hJ := hm hJ0 hJc
  have aux : ∀ {𝔪 : Modulus ℚ}, 𝔪 = ratModulus (Ideal.absNorm 𝔫.1) hN0 → ∀ hI₀ hJ₀, idealClass 𝔪 ⟨I, hI₀⟩ = idealClass 𝔪 ⟨J, hJ₀⟩ := by rintro _ rfl hI₀ hJ₀; exact (ratModulusEquivZMod _ hN0).injective <| Units.ext <| by rw [coe_ratModulusEquivZMod_idealClass, coe_ratModulusEquivZMod_idealClass]; exact (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hmod
  simp only [charOnIdeal, hI, hJ, ↓reduceDIte, aux (narrowRayModulus_eq_ratModulus 𝔫) hI hJ]

private theorem hypCharWeight_mul_coprime_pos (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) {q : ℕ} (hq0 : 0 < q) (hq : Nat.Coprime q (Ideal.absNorm 𝔫.1)) (a b : ℕ) : hypCharWeight 𝔫 ψ (q * a) (q * b) = charOnIdeal ψ (Ideal.span {(q : 𝓞 ℚ)}) * hypCharWeight 𝔫 ψ a b := by
  dsimp [hypCharWeight]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c hc ↦ ?_; rw [Finset.mul_sum]
  set N := Ideal.absNorm 𝔫.1; have hN0 : N ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2)
  have : NeZero N := ⟨hN0⟩; have hcN := Nat.dvd_of_mem_divisors hc; have hNc := Nat.div_dvd_of_dvd hcN; let q' : ℕ := ((ZMod.unitOfCoprime q hq)⁻¹ : (ZMod N)ˣ).val.val
  have hqq' : (q * q') % N = 1 % N := by
    have hz : ((q * q' : ℕ) : ZMod N) = (1 : ZMod N) := by push_cast; rw [show (q : ZMod N) = ((ZMod.unitOfCoprime q hq : (ZMod N)ˣ) : ZMod N) from rfl, show (q' : ZMod N) = (((ZMod.unitOfCoprime q hq)⁻¹ : (ZMod N)ˣ) : ZMod N) from ZMod.natCast_zmod_val _, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hv := congrArg ZMod.val hz; rwa [ZMod.val_natCast, ← Nat.cast_one (R := ZMod N), ZMod.val_natCast] at hv
  have hq'q : (q' * q) % N = 1 % N := by simpa [mul_comm] using hqq'
  have hq'_cop : Nat.Coprime q' N := (ZMod.isUnit_iff_coprime q' N).mp ⟨(ZMod.unitOfCoprime q hq)⁻¹, by simp [q']⟩
  have hcm : ∀ x, Nat.Coprime (x % N) N ↔ Nat.Coprime x N := fun x ↦ by rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one]; conv_rhs => rw [Nat.gcd_comm, Nat.gcd_rec]
  let wrap : ℕ → ℕ := fun x ↦ if x % N = 0 then N else x % N; have hwm : ∀ x, wrap x % N = x % N := fun x ↦ by dsimp [wrap]; split_ifs with h <;> simp [h]
  have hw_mem : ∀ {m a₀ b₀ u : ℕ}, Nat.Coprime m N → u ∈ hypCongLifts N a₀ b₀ c → wrap (m * u) ∈ hypCongLifts N (m * a₀) (m * b₀) c := fun {m a₀ b₀ u} hm hu ↦ by
    simp only [hypCongLifts, Finset.mem_filter, Finset.mem_Icc] at hu ⊢
    exact ⟨⟨by dsimp [wrap]; split_ifs with h; exacts [Nat.pos_of_ne_zero hN0, Nat.pos_of_ne_zero h], by dsimp [wrap]; split_ifs; exacts [le_rfl, (Nat.mod_lt _ (Nat.pos_of_ne_zero hN0)).le]⟩,
      by rw [← hcm, hwm, hcm]; exact hm.mul_left hu.2.1, by rw [← Nat.mod_mod_of_dvd (wrap _) hcN, hwm, Nat.mod_mod_of_dvd (m * u) hcN, Nat.mul_mod, hu.2.2.1, ← Nat.mul_mod], by rw [← Nat.mod_mod_of_dvd (wrap _) hNc, hwm, Nat.mod_mod_of_dvd (m * u) hNc, Nat.mul_mod, hu.2.2.2, ← Nat.mul_mod]⟩
  have hw_inv : ∀ {m₁ m₂ a₀ b₀ u : ℕ}, (m₁ * m₂) % N = 1 % N → u ∈ hypCongLifts N a₀ b₀ c → wrap (m₁ * wrap (m₂ * u)) = u := fun {m₁ m₂ a₀ b₀ u} hm hu ↦ by
    simp only [hypCongLifts, Finset.mem_filter, Finset.mem_Icc] at hu
    by_cases hN1 : N = 1
    · have hw1 : ∀ x, wrap x = 1 := fun x ↦ by dsimp [wrap]; simp [hN1, Nat.mod_one]
      simp only [hw1, hN1] at hu ⊢; omega
    · have hum : u % N = u := Nat.mod_eq_of_lt <| lt_of_le_of_ne hu.1.2 fun h ↦ by rw [h, Nat.coprime_self] at hu; exact hN1 hu.2.1
      have hmod : (m₁ * wrap (m₂ * u)) % N = u % N := by rw [Nat.mul_mod, hwm, ← Nat.mul_mod, ← mul_assoc, Nat.mul_mod (m₁ * m₂), hm, ← Nat.mul_mod, one_mul]
      dsimp [wrap]; rw [hmod]; split_ifs with h; · rw [hum] at h; omega
      · exact hum
  have hw_cong : ∀ {m₁ m₂ x d : ℕ}, (m₁ * m₂) % N = 1 % N → d ∣ N → (m₁ * (m₂ * x)) % d = x % d := fun {m₁ m₂ x d} hm hdN ↦ by rw [← mul_assoc, Nat.mul_mod, ← Nat.mod_mod_of_dvd (m₁ * m₂) hdN, hm, Nat.mod_mod_of_dvd 1 hdN, ← Nat.mul_mod, one_mul]
  symm; refine Finset.sum_bij' (fun u _ ↦ wrap (q * u)) (fun v _ ↦ wrap (q' * v)) (fun u hu ↦ hw_mem hq hu) (fun v hv ↦ by have h := hw_mem hq'_cop hv; simp only [hypCongLifts] at h ⊢; rwa [hw_cong hq'q hcN, hw_cong hq'q hNc] at h) (fun u hu ↦ hw_inv hq'q hu) (fun v hv ↦ hw_inv hqq' hv) fun u hu ↦ ?_
  simp only [hypCongLifts, Finset.mem_filter, Finset.mem_Icc] at hu; have hne : ∀ {x : ℕ}, 0 < x → Ideal.span {(x : 𝓞 ℚ)} ≠ ⊥ := fun hx ↦ by rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hx.ne'
  rw [← charOnIdeal_mul, show Ideal.span {(q : 𝓞 ℚ)} * Ideal.span {(u : 𝓞 ℚ)} = Ideal.span {((q * u : ℕ) : 𝓞 ℚ)} by rw [Ideal.span_singleton_mul_span_singleton]; push_cast; rfl]
  exact (charOnIdeal_eq_of_absNorm_modEq 𝔫 ψ (hne (by dsimp [wrap]; split_ifs with h; exacts [Nat.pos_of_ne_zero hN0, Nat.pos_of_ne_zero h])) (hne (Nat.mul_pos hq0 hu.1.1)) (by rw [absNorm_span_natCast_rat, ← hcm, hwm, hcm]; exact hq.mul_left hu.2.1) (by rw [absNorm_span_natCast_rat]; exact hq.mul_left hu.2.1) (by rw [absNorm_span_natCast_rat, absNorm_span_natCast_rat]; exact hwm _)).symm

private theorem absNorm_below_prime (v : HeightOneSpectrum (𝓞 ℚ)) : (Ideal.absNorm v.asIdeal).Prime := by
  have hp0 := Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot; have hp1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h ↦ v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  refine Nat.prime_def_lt'.mpr ⟨by omega, fun a ha2 halt ⟨b, hab⟩ ↦ ?_⟩
  rcases v.isPrime.mem_or_mem (by rw [← Nat.cast_mul, ← hab]; exact Ideal.absNorm_mem v.asIdeal : (a : 𝓞 ℚ) * b ∈ v.asIdeal) with hm | hm <;> (have hdvd := Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hm)); rw [absNorm_span_natCast_rat] at hdvd)
  · exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  · nlinarith [Nat.le_of_dvd (Nat.pos_of_ne_zero fun hb0 ↦ hp0 (by rw [hab, hb0, mul_zero])) hdvd]

private theorem absNorm_dvd_below_sq {d : ℕ} (hd : d.Prime) (w : HeightOneSpectrum (𝓞 (realQuadField d))) : Ideal.absNorm w.asIdeal ∣ (Ideal.absNorm (New.FinPlace.below ℚ w).asIdeal) ^ 2 := by simpa [absNorm_span_natCast_quad hd] using Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ((Ideal.mem_comap (f := algebraMap (𝓞 ℚ) (𝓞 (realQuadField d)))).mp (Ideal.absNorm_mem (New.FinPlace.below ℚ w).asIdeal))))
private theorem absNorm_inert_sq {d : ℕ} (hd : d.Prime) (w : HeightOneSpectrum (𝓞 (realQuadField d))) (hne : Ideal.absNorm w.asIdeal ≠ Ideal.absNorm (New.FinPlace.below ℚ w).asIdeal) : Ideal.absNorm w.asIdeal = (Ideal.absNorm (New.FinPlace.below ℚ w).asIdeal) ^ 2 := by
  obtain ⟨i, _, heq⟩ := (Nat.dvd_prime_pow (absNorm_below_prime (New.FinPlace.below ℚ w))).mp (absNorm_dvd_below_sq hd w); have h1 : Ideal.absNorm w.asIdeal ≠ 1 := fun h ↦ w.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h); have hi0 : i ≠ 0 := fun h ↦ h1 (by simp [heq, h]); have hi1 : i ≠ 1 := fun h ↦ hne (by simp [heq, h]); rw [heq, show i = 2 by omega]

private theorem inert_multiplicity_even {d : ℕ} (hd : d.Prime) (w : HeightOneSpectrum (𝓞 (realQuadField d))) (hinert : Ideal.absNorm w.asIdeal = (Ideal.absNorm (New.FinPlace.below ℚ w).asIdeal) ^ 2) (𝔞 : Ideal (𝓞 (realQuadField d))) (h𝔞 : 𝔞 ≠ ⊥) : Even (multiplicity (Ideal.absNorm (New.FinPlace.below ℚ w).asIdeal) (Ideal.absNorm 𝔞)) := by
  let q := Ideal.absNorm (New.FinPlace.below ℚ w).asIdeal; have hq := absNorm_below_prime (New.FinPlace.below ℚ w); have : Fact q.Prime := ⟨hq⟩; change Even (multiplicity q (Ideal.absNorm 𝔞))
  rw [show Ideal.absNorm 𝔞 = ((UniqueFactorizationMonoid.normalizedFactors 𝔞).map Ideal.absNorm).prod from by rw [← map_multiset_prod, associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors h𝔞)]]
  have heven : ∀ G : Multiset (Ideal (𝓞 (realQuadField d))), (∀ 𝔭 ∈ G, Ideal.absNorm 𝔭 ≠ 0 ∧ Even (multiplicity q (Ideal.absNorm 𝔭))) → Even (multiplicity q (G.map Ideal.absNorm).prod) := fun G ↦ by
    induction G using Multiset.induction_on with | empty => intro _; simp | @cons 𝔭 M ih =>
      intro hG; have hM0 : (M.map Ideal.absNorm).prod ≠ 0 := Multiset.prod_ne_zero fun hx ↦ by obtain ⟨r, hr, h0⟩ := Multiset.mem_map.mp hx; exact (hG r (Multiset.mem_cons_of_mem hr)).1 h0
      rw [Multiset.map_cons, Multiset.prod_cons, Nat.multiplicity_mul (hG 𝔭 (Multiset.mem_cons_self _ _)).1 hM0]; exact (hG 𝔭 (Multiset.mem_cons_self _ _)).2.add (ih fun r hr ↦ hG r (Multiset.mem_cons_of_mem hr))
  refine heven _ fun 𝔭 h𝔭 ↦ ?_; have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor 𝔭 h𝔭; have h𝔭p := Ideal.isPrime_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr)
  have h0 : Ideal.absNorm 𝔭 ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr hirr.ne_zero; refine ⟨h0, ?_⟩
  by_cases hqd : q ∣ Ideal.absNorm 𝔭
  · let 𝔭' : HeightOneSpectrum (𝓞 (realQuadField d)) := ⟨𝔭, h𝔭p, hirr.ne_zero⟩
    have hqq' : q = Ideal.absNorm (New.FinPlace.below ℚ 𝔭').asIdeal := (((absNorm_below_prime _).dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow (hqd.trans (absNorm_dvd_below_sq hd 𝔭')))).symm
    have heq_w : 𝔭 = w.asIdeal := by
      by_contra hne; have hcop := Ideal.isCoprime_iff_sup_eq.mpr (Ideal.IsMaximal.coprime_of_ne (h𝔭p.isMaximal hirr.ne_zero) w.isMaximal hne)
      have hm1' : (Ideal.absNorm (New.FinPlace.below ℚ w).asIdeal : 𝓞 ℚ) ∈ (New.FinPlace.below ℚ 𝔭').asIdeal := by rw [show Ideal.absNorm (New.FinPlace.below ℚ w).asIdeal = Ideal.absNorm (New.FinPlace.below ℚ 𝔭').asIdeal from hqq']; exact Ideal.absNorm_mem _
      have hm1 : ((q : ℕ) : 𝓞 (realQuadField d)) ∈ 𝔭 := (Ideal.mem_comap (f := algebraMap (𝓞 ℚ) (𝓞 (realQuadField d)))).mp hm1'; have hm2 : ((q : ℕ) : 𝓞 (realQuadField d)) ∈ w.asIdeal := (Ideal.mem_comap (f := algebraMap (𝓞 ℚ) (𝓞 (realQuadField d)))).mp (Ideal.absNorm_mem (New.FinPlace.below ℚ w).asIdeal)
      have hdvd := Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp (hcop.mul_dvd (Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hm1))) (Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hm2)))))
      rw [map_mul Ideal.absNorm, hinert, absNorm_span_natCast_quad hd] at hdvd; dsimp only [q] at hdvd
      have hle := Nat.le_of_dvd Nat.zero_lt_one ((Nat.mul_dvd_mul_iff_right (pow_pos hq.pos 2)).mp (by simpa using hdvd)); have h1 : Ideal.absNorm 𝔭 ≠ 1 := fun h ↦ h𝔭p.ne_top (Ideal.absNorm_eq_one_iff.mp h); omega
    rw [heq_w, hinert, Nat.multiplicity_prime_pow]; exact ⟨1, rfl⟩
  · rw [multiplicity_eq_zero_of_not_dvd hqd]; exact ⟨0, rfl⟩

private theorem inert_cancellation {k A q : ℕ} (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) (v : HeightOneSpectrum (𝓞 ℚ)) (hq_eq : q = Ideal.absNorm v.asIdeal) (hA0 : A ≠ 0) (hv_ndvd : ¬ v.asIdeal ∣ 𝔫.1) (P : ℕ × ℕ → Prop) [DecidablePred P] (hP_mul : ∀ a b, P (q * a, q * b) ↔ P (a, b)) :
    ∑ p ∈ (hypDivisorPairs (A * q ^ 2)).filter (fun ab ↦ P ab ∧ ¬ (q ∣ ab.1 ∧ q ∣ ab.2)), eichlerSelbergHypWeight k p.1 p.2 * hypCharWeight 𝔫 ψ p.1 p.2 = ∑ p ∈ (hypDivisorPairs (A * q ^ 2)).filter P, eichlerSelbergHypWeight k p.1 p.2 * hypCharWeight 𝔫 ψ p.1 p.2 - charOnIdeal ψ v.asIdeal * (q : ℂ) ^ (k - 1) * ∑ p ∈ (hypDivisorPairs A).filter P, eichlerSelbergHypWeight k p.1 p.2 * hypCharWeight 𝔫 ψ p.1 p.2 := by
  have hq : q.Prime := hq_eq ▸ absNorm_below_prime v; have hAq0 : A * q ^ 2 ≠ 0 := mul_ne_zero hA0 (pow_ne_zero 2 hq.ne_zero)
  have hpart := Finset.sum_filter_add_sum_filter_not ((hypDivisorPairs (A * q ^ 2)).filter P) (fun ab ↦ ¬ (q ∣ ab.1 ∧ q ∣ ab.2)) (fun p ↦ eichlerSelbergHypWeight k p.1 p.2 * hypCharWeight 𝔫 ψ p.1 p.2); simp only [Finset.filter_filter, not_not] at hpart
  have hmem_v : v.asIdeal ∈ integralIdealsPrimeTo (narrowRayModulus 𝔫) := by rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff_sup_eq_top]; exact ⟨v.ne_bot, by_contra fun hne ↦ hv_ndvd (Ideal.dvd_iff_le.mpr (le_sup_right.trans (v.isMaximal.eq_of_le hne le_sup_left).ge))⟩
  have hqN : Nat.Coprime q (Ideal.absNorm 𝔫.1) := by rw [narrowRayModulus_eq_ratModulus 𝔫, Modulus.mem_integralIdealsPrimeTo, isCoprimeTo_ratModulus_iff v.ne_bot] at hmem_v; rwa [hq_eq]
  have hchar_v : charOnIdeal ψ (Ideal.span {(q : 𝓞 ℚ)}) = charOnIdeal ψ v.asIdeal := charOnIdeal_eq_of_absNorm_modEq 𝔫 ψ (by rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hq.ne_zero) v.ne_bot (by rwa [absNorm_span_natCast_rat]) (by rwa [← hq_eq]) (by rw [absNorm_span_natCast_rat, hq_eq])
  have hmul_sum : ∑ p ∈ (hypDivisorPairs (A * q ^ 2)).filter (fun ab ↦ P ab ∧ q ∣ ab.1 ∧ q ∣ ab.2), eichlerSelbergHypWeight k p.1 p.2 * hypCharWeight 𝔫 ψ p.1 p.2 = charOnIdeal ψ v.asIdeal * (q : ℂ) ^ (k - 1) * ∑ p ∈ (hypDivisorPairs A).filter P, eichlerSelbergHypWeight k p.1 p.2 * hypCharWeight 𝔫 ψ p.1 p.2 := by
    rw [Finset.mul_sum]; symm; refine Finset.sum_bij' (fun p _ ↦ (q * p.1, q * p.2)) (fun p _ ↦ (p.1 / q, p.2 / q)) (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun p _ ↦ by ext <;> simp [Nat.mul_div_cancel_left _ hq.pos]) (fun p hp ↦ by simp only [Finset.mem_filter] at hp; ext <;> simp [Nat.mul_div_cancel' hp.2.2.1, Nat.mul_div_cancel' hp.2.2.2]) fun p hp ↦ ?_
    · simp only [Finset.mem_filter, mem_hypDivisorPairs hA0, mem_hypDivisorPairs hAq0] at hp ⊢; exact ⟨⟨by rw [← hp.1.1]; ring, fun h ↦ hp.1.2 (Nat.mul_left_cancel hq.pos h)⟩, (hP_mul _ _).mpr hp.2, dvd_mul_right _ _, dvd_mul_right _ _⟩
    · simp only [Finset.mem_filter, mem_hypDivisorPairs hAq0, mem_hypDivisorPairs hA0] at hp ⊢; exact ⟨⟨Nat.mul_left_cancel (pow_pos hq.pos 2) (by rw [show q ^ 2 * (p.1 / q * (p.2 / q)) = (q * (p.1 / q)) * (q * (p.2 / q)) by ring, Nat.mul_div_cancel' hp.2.2.1, Nat.mul_div_cancel' hp.2.2.2, hp.1.1, mul_comm]), fun h ↦ hp.1.2 (by rw [← Nat.mul_div_cancel' hp.2.2.1, ← Nat.mul_div_cancel' hp.2.2.2, h])⟩, by rw [← hP_mul, Nat.mul_div_cancel' hp.2.2.1, Nat.mul_div_cancel' hp.2.2.2]; exact hp.2.1⟩
    · simp only [Finset.mem_filter, hypDivisorPairs] at hp; have hne_q : q * p.1 ≠ q * p.2 := fun h ↦ hp.1.2 (Nat.mul_left_cancel hq.pos h); have hw : eichlerSelbergHypWeight k (q * p.1) (q * p.2) = (q : ℂ) ^ (k - 1) * eichlerSelbergHypWeight k p.1 p.2 := by simp only [eichlerSelbergHypWeight, ite_eq_right_iff.mpr fun h ↦ absurd h hp.1.2, ite_eq_right_iff.mpr fun h ↦ absurd h hne_q]; rw [Nat.mul_min_mul_left, Nat.cast_mul, mul_pow]; ring
      rw [hw, hypCharWeight_mul_coprime_pos 𝔫 ψ hq.pos hqN, hchar_v]; ring
  rw [hmul_sum] at hpart; exact eq_sub_of_add_eq hpart

/-! ### Main theorems -/

/-- `rationalTestOp` preserves `CuspFormsChar k 𝔫 ψ`. -/
theorem rationalTestOp_mem_cuspFormsChar {d k m : ℕ} (𝔫 : (Ideal (𝓞 ℚ))⁰)
    (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) (v_ℓ : HeightOneSpectrum (𝓞 ℚ))
    (S : List (HeightOneSpectrum (𝓞 (realQuadField d)))) {f : AdelicFn ℚ}
    (hf : f ∈ CuspFormsChar (k : ℤ) 𝔫 ψ) :
    rationalTestOp d k m 𝔫 v_ℓ S f ∈ CuspFormsChar (k : ℤ) 𝔫 ψ := by
  have hd : ∀ (v : HeightOneSpectrum (𝓞 ℚ)) {g}, g ∈ CuspFormsChar (k : ℤ) 𝔫 ψ → diamondOpOfPrime 𝔫 v g ∈ CuspFormsChar (k : ℤ) 𝔫 ψ := fun v g hg ↦ by
    dsimp [diamondOpOfPrime]; split_ifs with h
    · have hgd := (Submodule.mem_iInf _).1 hg.1.2 ⟨FractionalIdeal.mk0 ℚ (primeIdeal0 v), h⟩; rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hgd; rw [hgd]; exact Submodule.smul_mem _ _ hg
    · exact Submodule.zero_mem _
  have hp : ∀ w {g}, g ∈ CuspFormsChar (k : ℤ) 𝔫 ψ → baseChangePrimeOp d k 𝔫 w g ∈ CuspFormsChar (k : ℤ) 𝔫 ψ := fun w g hg ↦ by
    dsimp [baseChangePrimeOp]; split_ifs <;> [exact heckeT_mem_CuspFormsChar hg; refine Submodule.sub_mem _ (by rw [pow_two, mul_apply_eq_comp]; exact heckeT_mem_CuspFormsChar (heckeT_mem_CuspFormsChar hg)) (Submodule.smul_mem _ _ (hd _ hg))]
  have hw : ∀ L {g}, g ∈ CuspFormsChar (k : ℤ) 𝔫 ψ → baseChangeWordOp d k 𝔫 L g ∈ CuspFormsChar (k : ℤ) 𝔫 ψ := fun L ↦ by induction L with | nil => intro g hg; simpa [baseChangeWordOp] using hg | cons w ws ih => intro g hg; simpa [baseChangeWordOp, List.prod_cons, mul_apply_eq_comp] using hp w (ih hg)
  have hu : ∀ n {g}, g ∈ CuspFormsChar (k : ℤ) 𝔫 ψ → ((heckeU (k : ℤ) 𝔫 (primeIdeal0 v_ℓ)) ^ n) g ∈ CuspFormsChar (k : ℤ) 𝔫 ψ := fun n ↦ by induction n with | zero => intro g hg; simpa using hg | succ n ih => intro g hg; rw [pow_succ', mul_apply_eq_comp]; exact heckeU_mem_CuspFormsChar (ih hg)
  exact hu (2 * m + 1) (hw S hf)

/-- Every `γ ∈ GL₂⁺(K_d)` has rational twisted-norm trace and positive rational twisted-norm
determinant (since `σ(N_σ(γ)) = γ⁻¹ N_σ(γ) γ`; Saito 1975 Ch. II Lemma 2.5). -/
theorem twistedNorm_hyperbolic_rational_eigs {d : ℕ} (hd : d.Prime)
    [NumberField.IsTotallyReal (realQuadField d)] {γ : GL (Fin 2) (realQuadField d)}
    (hpos : γ ∈ GL2Plus (realQuadField d)) (_hhyp : IsTwistedHyperbolic d γ) :
    ∃ t n : ℚ, (0 : ℚ) < n ∧
      Matrix.trace (twistedNormGL2 d γ : Matrix (Fin 2) (Fin 2) (realQuadField d)) =
        algebraMap ℚ (realQuadField d) t ∧
      ((twistedNormGL2 d γ).det : realQuadField d) =
        algebraMap ℚ (realQuadField d) n := by
  let σ := quadGalAut d; have hσ_sq : sigmaGL2 d (sigmaGL2 d γ) = γ := by ext i j; simp [sigmaGL2, quadGalAut_sq hd]
  have hconj : sigmaGL2 d (twistedNormGL2 d γ) = γ⁻¹ * twistedNormGL2 d γ * γ := by simp only [twistedNormGL2, map_mul, hσ_sq]; group
  have hfixed : ∀ x : realQuadField d, σ x = x → ∃ q : ℚ, x = algebraMap ℚ (realQuadField d) q := fun x hx ↦ by
    let H : Subgroup (realQuadField d ≃ₐ[ℚ] realQuadField d) := Subgroup.zpowers σ
    have hxH : x ∈ IntermediateField.fixedField H := by
      rw [IntermediateField.mem_fixedField_iff]; intro g hg; obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg; clear hg; have hσ_inv : σ⁻¹ x = x := by conv_lhs => rw [← hx]; simp
      induction m using Int.induction_on with | zero => simp | succ n ih => rw [zpow_add, zpow_one, AlgEquiv.mul_apply, hx, ih] | pred n ih => rw [sub_eq_add_neg, zpow_add, zpow_neg_one, AlgEquiv.mul_apply, hσ_inv, ih]
    have hcard_gt : 1 < Nat.card H := by let : Fintype H := Fintype.ofFinite H; rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card_iff.mpr ⟨⟨σ, Subgroup.mem_zpowers σ⟩, 1, fun h ↦ quadGalAut_ne_one hd (congrArg Subtype.val h)⟩
    have hmul := Module.finrank_mul_finrank ℚ (IntermediateField.fixedField H) (realQuadField d); rw [finrank_realQuadField_of_prime hd, IntermediateField.finrank_fixedField_eq_card] at hmul
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp (IntermediateField.finrank_eq_one_iff.mp (by nlinarith) ▸ hxH); exact ⟨q, hq.symm⟩
  obtain ⟨t, ht⟩ := hfixed (Matrix.trace (twistedNormGL2 d γ : Matrix (Fin 2) (Fin 2) (realQuadField d))) (by
    have h1 : σ (Matrix.trace (twistedNormGL2 d γ : Matrix (Fin 2) (Fin 2) (realQuadField d))) = Matrix.trace ((sigmaGL2 d (twistedNormGL2 d γ) : GL (Fin 2) (realQuadField d)) : Matrix (Fin 2) (Fin 2) (realQuadField d)) := by simp [Matrix.trace, Fin.sum_univ_two, sigmaGL2, σ]
    rw [h1, hconj]; simp only [Units.val_mul]; rw [Matrix.trace_mul_cycle]; simp)
  obtain ⟨n, hn⟩ := hfixed ((twistedNormGL2 d γ).det : realQuadField d) (by
    have h1 : σ ((twistedNormGL2 d γ).det : realQuadField d) = ((sigmaGL2 d (twistedNormGL2 d γ)).det : realQuadField d) := by change σ (twistedNormGL2 d γ : Matrix (Fin 2) (Fin 2) (realQuadField d)).det = ((sigmaGL2 d (twistedNormGL2 d γ) : GL (Fin 2) (realQuadField d)) : Matrix (Fin 2) (Fin 2) (realQuadField d)).det; simpa [sigmaGL2, σ] using RingHom.map_det σ.toRingHom (twistedNormGL2 d γ : Matrix (Fin 2) (Fin 2) (realQuadField d))
    rw [h1, hconj]; simp [mul_assoc, mul_comm])
  refine ⟨t, n, ?_, ht, hn⟩; have hγpos := mem_GL2Plus_iff.mp hpos
  have hNpos : NumberField.IsTotallyPositive ((twistedNormGL2 d γ).det : realQuadField d) := by
    have heq : ((twistedNormGL2 d γ).det : realQuadField d) = (γ.det : realQuadField d) * σ (γ.det : realQuadField d) := by simp only [twistedNormGL2, map_mul, Units.val_mul]; congr 1; change ((sigmaGL2 d γ : GL (Fin 2) (realQuadField d)) : Matrix (Fin 2) (Fin 2) (realQuadField d)).det = σ (γ : Matrix (Fin 2) (Fin 2) (realQuadField d)).det; simpa [sigmaGL2, σ] using (RingHom.map_det σ.toRingHom (γ : Matrix (Fin 2) (Fin 2) (realQuadField d))).symm
    rw [heq]; exact hγpos.mul (hγpos.map σ.toRingHom)
  rw [hn] at hNpos; have hlt := NumberField.isTotallyPositive_iff.mp hNpos (Classical.arbitrary _) (IsTotallyReal.isReal _); simp at hlt; exact hlt

/-- Scaling invariance `c_{N, ψ}(q a, q b) = ψ(q) · c_{N, ψ}(a, b)` for `0 < q` coprime to `N`. -/
theorem hypCharWeight_mul_coprime (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    {q : ℕ} (hq0 : 0 < q) (hq : Nat.Coprime q (Ideal.absNorm 𝔫.1)) (a b : ℕ) :
    hypCharWeight 𝔫 ψ (q * a) (q * b) =
      charOnIdeal ψ (Ideal.span {(q : 𝓞 ℚ)}) * hypCharWeight 𝔫 ψ a b :=
  hypCharWeight_mul_coprime_pos 𝔫 ψ hq0 hq a b

/-- Eigenvalue of `baseChangePrimeOp d k 𝔫 w` on an eigenform `f ∈ CuspFormsChar k 𝔫 ψ`. -/
theorem baseChangePrimeOp_eigenvalue {d k : ℕ} (𝔫 : (Ideal (𝓞 ℚ))⁰)
    (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) {f : AdelicFn ℚ}
    (hf : f ∈ CuspFormsChar (k : ℤ) 𝔫 ψ) (w : HeightOneSpectrum (𝓞 (realQuadField d)))
    (hw : ¬ (New.FinPlace.below ℚ w).asIdeal ∣ 𝔫.1) (c : ℂ)
    (heig : heckeT (k : ℤ) 𝔫 (primeIdeal0 (New.FinPlace.below ℚ w)) f = c • f) :
    baseChangePrimeOp d k 𝔫 w f =
      (if Ideal.absNorm w.asIdeal = Ideal.absNorm (New.FinPlace.below ℚ w).asIdeal then c
       else c ^ 2 - 2 * charOnIdeal ψ (New.FinPlace.below ℚ w).asIdeal *
         ((Ideal.absNorm (New.FinPlace.below ℚ w).asIdeal : ℂ) ^ (k - 1))) • f := by
  dsimp [baseChangePrimeOp]; split_ifs with h; · exact heig
  · set v := New.FinPlace.below ℚ w; have hsq : ((heckeT (k : ℤ) 𝔫 (primeIdeal0 v)) ^ 2) f = (c ^ 2) • f := by rw [pow_two, mul_apply_eq_comp, heig, map_smul, heig, smul_smul, pow_two]
    have hmem : v.asIdeal ∈ integralIdealsPrimeTo (narrowRayModulus 𝔫) := by rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff_sup_eq_top]; exact ⟨v.ne_bot, by_contra fun hne ↦ hw (Ideal.dvd_iff_le.mpr (le_sup_right.trans (v.isMaximal.eq_of_le hne le_sup_left).ge))⟩
    let v_id : idealsPrimeTo (narrowRayModulus 𝔫) := TauCeti.NumberFieldArithmetic.integralIdealsAwayHom ℚ (narrowRayModulus 𝔫).support ⟨v.asIdeal, hmem⟩
    have hv_frac : (v_id : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ) = FractionalIdeal.mk0 ℚ (primeIdeal0 v) := Units.ext (by simp [v_id, TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom])
    have hv_mem : FractionalIdeal.mk0 ℚ (primeIdeal0 v) ∈ idealsPrimeTo (narrowRayModulus 𝔫) := by rw [← hv_frac]; exact v_id.2
    have hdiam : diamondOpOfPrime 𝔫 v f = (charOnIdeal ψ v.asIdeal) • f := by
      have hfd := (Submodule.mem_iInf _).1 hf.1.2 v_id; rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hfd
      have hite : diamondOpOfPrime 𝔫 v = diamond 𝔫 v_id := by simp only [diamondOpOfPrime, hv_mem, ↓reduceDIte]; congr 1; exact Subtype.ext hv_frac.symm
      rw [hite, hfd]; simp only [charOnIdeal, hmem, ↓reduceDIte, idealClass_apply, v_id]
    rw [LinearMap.sub_apply, LinearMap.smul_apply, hsq, hdiam, smul_smul, ← sub_smul]; congr 1; ring

/-- **Explicit `g = 1` hyperbolic matching (Saito 1975 Ch. II):** for any splitting prime `d` and
squarefree word `S` prime to `𝔫_d`, `twistedHyperbolicTerm = rationalHyperbolicTerm`. -/
theorem twistedHyperbolicTerm_eq_rationalHyperbolicTerm {d ℓ k m T : ℕ}
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (hℓ : ℓ.Prime) (hℓ_odd : Odd ℓ)
    (hsplit : IsSplittingPrime (Ideal.absNorm 𝔫.1) ℓ T d)
    (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (S : List (HeightOneSpectrum (𝓞 (realQuadField d))))
    (hS : ∀ w ∈ S, ¬ w.asIdeal ∣ (liftLevel d 𝔫).1)
    (hS_nodup : (S.map (New.FinPlace.below ℚ)).Nodup) :
    twistedHyperbolicTerm d ℓ k m 𝔫 ψ S = rationalHyperbolicTerm d ℓ k m 𝔫 ψ S := by
  classical
  let _ := hℓ_odd; have hd : d.Prime := hsplit.1; obtain ⟨𝔭₁, _, _, _, _, h𝔭₁_norm, _⟩ := exists_split_primes_realQuadField hd hsplit.2.2.1 hℓ hsplit.2.2.2.2.1.symm (Or.inr hsplit.2.2.2.2.2.1)
  have hbelow_eq : ∀ {v₁ v₂ : HeightOneSpectrum (𝓞 ℚ)}, Ideal.absNorm v₁.asIdeal = Ideal.absNorm v₂.asIdeal → v₁ = v₂ := fun {v₁ v₂} heq ↦ by
    by_contra hne; have hcop := Ideal.isCoprime_iff_sup_eq.mpr (Ideal.IsMaximal.coprime_of_ne v₁.isMaximal v₂.isMaximal (fun h ↦ hne (HeightOneSpectrum.ext h)))
    have hndvd := Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp (hcop.mul_dvd (Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.absNorm_mem _)))) (Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (show ((Ideal.absNorm v₁.asIdeal : ℕ) : 𝓞 ℚ) ∈ v₂.asIdeal by rw [heq]; exact Ideal.absNorm_mem _))))))
    rw [map_mul Ideal.absNorm, ← heq, absNorm_span_natCast_rat] at hndvd; nlinarith [Nat.le_of_dvd (absNorm_below_prime v₁).pos hndvd, (absNorm_below_prime v₁).two_le]
  have hinert_ne_ell : ∀ w : HeightOneSpectrum (𝓞 (realQuadField d)), Ideal.absNorm w.asIdeal ≠ Ideal.absNorm (New.FinPlace.below ℚ w).asIdeal → Ideal.absNorm (New.FinPlace.below ℚ w).asIdeal ≠ ℓ := fun w hne hqℓ ↦ by
    have hsq := absNorm_inert_sq hd w hne; rw [hqℓ] at hsq; have hm1' : (ℓ : 𝓞 ℚ) ∈ (New.FinPlace.below ℚ w).asIdeal := by rw [← hqℓ]; exact Ideal.absNorm_mem _
    have hm1 : ((ℓ : ℕ) : 𝓞 (realQuadField d)) ∈ w.asIdeal := (Ideal.mem_comap (f := algebraMap (𝓞 ℚ) (𝓞 (realQuadField d)))).mp hm1'; have hm2 : ((ℓ : ℕ) : 𝓞 (realQuadField d)) ∈ 𝔭₁.asIdeal := by rw [← h𝔭₁_norm]; exact Ideal.absNorm_mem _
    have hcop := Ideal.isCoprime_iff_sup_eq.mpr (Ideal.IsMaximal.coprime_of_ne w.isMaximal 𝔭₁.isMaximal (fun h ↦ by rw [h, h𝔭₁_norm] at hsq; nlinarith [hℓ.two_le]))
    have hndvd := Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp (hcop.mul_dvd (Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hm1))) (Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hm2)))))
    rw [map_mul Ideal.absNorm, hsq, h𝔭₁_norm, absNorm_span_natCast_quad hd] at hndvd; nlinarith [Nat.le_of_dvd (pow_pos hℓ.pos 2) hndvd, hℓ.two_le]
  have hbelow_ndvd : ∀ w ∈ S, ¬ (New.FinPlace.below ℚ w).asIdeal ∣ 𝔫.1 := fun w hw hdvd ↦ hS w hw (Ideal.dvd_iff_le.mpr (Ideal.map_le_of_le_comap (Ideal.dvd_iff_le.mp hdvd)))
  have hD_ndvd : ∀ (q : ℕ) (ws : List (HeightOneSpectrum (𝓞 (realQuadField d)))), q.Prime → (∀ u ∈ ws, Ideal.absNorm (New.FinPlace.below ℚ u).asIdeal ≠ q) → ¬ q ∣ (ws.map fun u ↦ Ideal.absNorm u.asIdeal).prod := fun q ws hq hne hdvd ↦ by
    induction ws with | nil => exact hq.not_dvd_one (by simpa using hdvd) | cons u us ih =>
      rw [List.map_cons, List.prod_cons] at hdvd; rcases hq.dvd_mul.mp hdvd with h1 | h2 <;> [exact hne u (by simp) (((absNorm_below_prime (New.FinPlace.below ℚ u)).dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow (h1.trans (absNorm_dvd_below_sq hd u)))); exact ih (fun x hx ↦ hne x (by simp [hx])) h2]
  have hind : ∀ (L : List (HeightOneSpectrum (𝓞 (realQuadField d)))) (M : ℕ), M ≠ 0 → (∀ w ∈ L, ¬ (New.FinPlace.below ℚ w).asIdeal ∣ 𝔫.1) → (L.map (New.FinPlace.below ℚ)).Nodup →
      (∀ w ∈ L, Ideal.absNorm w.asIdeal ≠ Ideal.absNorm (New.FinPlace.below ℚ w).asIdeal → ¬ Ideal.absNorm (New.FinPlace.below ℚ w).asIdeal ∣ M) → ((bcDetExpansion d k 𝔫 ψ L).map fun p ↦ p.1 * eichlerSelbergHypSum k 𝔫 ψ (M * p.2)).sum =
        ∑ p ∈ (hypDivisorPairs (M * (L.map fun w ↦ Ideal.absNorm w.asIdeal).prod)).filter (fun ab ↦ ∀ w ∈ L, Ideal.absNorm w.asIdeal ≠ Ideal.absNorm (New.FinPlace.below ℚ w).asIdeal → ¬ (Ideal.absNorm (New.FinPlace.below ℚ w).asIdeal ∣ ab.1 ∧ Ideal.absNorm (New.FinPlace.below ℚ w).asIdeal ∣ ab.2)), eichlerSelbergHypWeight k p.1 p.2 * hypCharWeight 𝔫 ψ p.1 p.2 := fun L ↦ by
    induction L with | nil => intro M _ _ _ _; simp [bcDetExpansion, eichlerSelbergHypSum] | cons w ws ih =>
      intro M hM0 hL_ndvd hL_nodup hM_inert; have hws_ndvd : ∀ u ∈ ws, ¬ (New.FinPlace.below ℚ u).asIdeal ∣ 𝔫.1 := fun u hu ↦ hL_ndvd u (by simp [hu]); have hws_nodup := (List.nodup_cons.mp hL_nodup).2; have hq_ne_ws : ∀ u ∈ ws, Ideal.absNorm (New.FinPlace.below ℚ u).asIdeal ≠ Ideal.absNorm (New.FinPlace.below ℚ w).asIdeal := fun u hu heq ↦ (List.nodup_cons.mp hL_nodup).1 (List.mem_map.mpr ⟨u, hu, hbelow_eq heq⟩); let v := New.FinPlace.below ℚ w; let q := Ideal.absNorm v.asIdeal; have hq := absNorm_below_prime v
      have hih_pow : ∀ j : ℕ, ((bcDetExpansion d k 𝔫 ψ ws).map fun p ↦ p.1 * eichlerSelbergHypSum k 𝔫 ψ (M * q ^ j * p.2)).sum = ∑ p ∈ (hypDivisorPairs (M * q ^ j * (ws.map fun w ↦ Ideal.absNorm w.asIdeal).prod)).filter (fun ab ↦ ∀ u ∈ ws, Ideal.absNorm u.asIdeal ≠ Ideal.absNorm (New.FinPlace.below ℚ u).asIdeal → ¬ (Ideal.absNorm (New.FinPlace.below ℚ u).asIdeal ∣ ab.1 ∧ Ideal.absNorm (New.FinPlace.below ℚ u).asIdeal ∣ ab.2)), eichlerSelbergHypWeight k p.1 p.2 * hypCharWeight 𝔫 ψ p.1 p.2 := fun j ↦
        ih (M * q ^ j) (mul_ne_zero hM0 (pow_ne_zero j hq.ne_zero)) hws_ndvd hws_nodup fun u hu hinert hdvd ↦ (absNorm_below_prime (New.FinPlace.below ℚ u)).dvd_mul.mp hdvd |>.elim (hM_inert u (by simp [hu]) hinert) fun h2 ↦ hq_ne_ws u hu (((hq.dvd_iff_eq (absNorm_below_prime _).ne_one).mp ((absNorm_below_prime _).dvd_of_dvd_pow h2)).symm)
      by_cases hsplit_w : Ideal.absNorm w.asIdeal = q
      · rw [show ((bcDetExpansion d k 𝔫 ψ (w :: ws)).map fun p ↦ p.1 * eichlerSelbergHypSum k 𝔫 ψ (M * p.2)).sum = ((bcDetExpansion d k 𝔫 ψ ws).map fun p ↦ p.1 * eichlerSelbergHypSum k 𝔫 ψ (M * q ^ 1 * p.2)).sum by rw [bcDetExpansion]; dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ absurd hsplit_w h]; simp only [List.map_map, Function.comp_def]; congr 2; ext p; dsimp only [q, v]; ring_nf, hih_pow 1, List.map_cons, List.prod_cons, hsplit_w, pow_one, ← mul_assoc]
        refine Finset.sum_congr (by ext ab; simp only [Finset.mem_filter, List.mem_cons]; exact and_congr_right fun _ ↦ ⟨fun h u hu ↦ by rcases hu with rfl | hu'; exact fun hi ↦ absurd hsplit_w hi; exact h u hu', fun h u hu ↦ h u (.inr hu)⟩) fun _ _ ↦ rfl
      · have hsq := absNorm_inert_sq hd w hsplit_w
        have hLHS : ((bcDetExpansion d k 𝔫 ψ (w :: ws)).map fun p ↦ p.1 * eichlerSelbergHypSum k 𝔫 ψ (M * p.2)).sum = ((bcDetExpansion d k 𝔫 ψ ws).map fun p ↦ p.1 * eichlerSelbergHypSum k 𝔫 ψ (M * q ^ 2 * p.2)).sum - charOnIdeal ψ v.asIdeal * (q : ℂ) ^ (k - 1) * ((bcDetExpansion d k 𝔫 ψ ws).map fun p ↦ p.1 * eichlerSelbergHypSum k 𝔫 ψ (M * q ^ 0 * p.2)).sum := by
          rw [bcDetExpansion]; dsimp only; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsplit_w, List.map_append, List.sum_append, List.map_map, List.map_map,
            show ((bcDetExpansion d k 𝔫 ψ ws).map ((fun p ↦ p.1 * eichlerSelbergHypSum k 𝔫 ψ (M * p.2)) ∘ fun p ↦ (p.1, p.2 * q ^ 2))).sum = ((bcDetExpansion d k 𝔫 ψ ws).map fun x ↦ x.1 * eichlerSelbergHypSum k 𝔫 ψ (M * q ^ 2 * x.2)).sum by congr 2; ext p; dsimp [Function.comp_def]; ring_nf,
            show ((bcDetExpansion d k 𝔫 ψ ws).map ((fun p ↦ p.1 * eichlerSelbergHypSum k 𝔫 ψ (M * p.2)) ∘ fun p ↦ (-p.1 * charOnIdeal ψ v.asIdeal * (q : ℂ) ^ (k - 1), p.2))).sum = -(charOnIdeal ψ v.asIdeal * (q : ℂ) ^ (k - 1) * ((bcDetExpansion d k 𝔫 ψ ws).map fun x ↦ x.1 * eichlerSelbergHypSum k 𝔫 ψ (M * q ^ 0 * x.2)).sum) by rw [← neg_mul, ← List.sum_map_mul_left]; congr 2; ext x; dsimp [Function.comp_def]; simp only [mul_one]; ring, sub_eq_add_neg]
        rw [hLHS, hih_pow 2, hih_pow 0]; simp only [pow_zero, mul_one]
        have hDws0 : (ws.map fun u ↦ Ideal.absNorm u.asIdeal).prod ≠ 0 := List.prod_ne_zero fun hx ↦ by obtain ⟨u, _, hu0⟩ := List.mem_map.mp hx; exact Ideal.absNorm_eq_zero_iff.not.mpr u.ne_bot hu0
        have hcancel := inert_cancellation (k := k) 𝔫 ψ v rfl (mul_ne_zero hM0 hDws0) (hL_ndvd w (by simp)) (fun ab ↦ ∀ u ∈ ws, Ideal.absNorm u.asIdeal ≠ Ideal.absNorm (New.FinPlace.below ℚ u).asIdeal → ¬ (Ideal.absNorm (New.FinPlace.below ℚ u).asIdeal ∣ ab.1 ∧ Ideal.absNorm (New.FinPlace.below ℚ u).asIdeal ∣ ab.2))
          (fun a b ↦ ⟨fun h u hu hinert hdvds ↦ h u hu hinert ⟨dvd_mul_of_dvd_right hdvds.1 _, dvd_mul_of_dvd_right hdvds.2 _⟩, fun h u hu hinert hdvds ↦ let hp := absNorm_below_prime (New.FinPlace.below ℚ u); h u hu hinert ⟨(hp.dvd_mul.mp hdvds.1).resolve_left fun h' ↦ hq_ne_ws u hu ((hq.dvd_iff_eq hp.ne_one).mp h').symm, (hp.dvd_mul.mp hdvds.2).resolve_left fun h' ↦ hq_ne_ws u hu ((hq.dvd_iff_eq hp.ne_one).mp h').symm⟩⟩)
        dsimp only [q, v] at hcancel ⊢; rw [show M * Ideal.absNorm v.asIdeal ^ 2 * (ws.map fun w ↦ Ideal.absNorm w.asIdeal).prod = M * (ws.map fun u ↦ Ideal.absNorm u.asIdeal).prod * Ideal.absNorm v.asIdeal ^ 2 by ring, ← hcancel, List.map_cons, List.prod_cons, hsq, show M * (Ideal.absNorm v.asIdeal ^ 2 * (ws.map fun w ↦ Ideal.absNorm w.asIdeal).prod) = M * (ws.map fun u ↦ Ideal.absNorm u.asIdeal).prod * Ideal.absNorm v.asIdeal ^ 2 by ring]
        refine Finset.sum_congr (by ext ab; simp only [Finset.mem_filter, List.mem_cons]; exact and_congr_right fun _ ↦ ⟨fun h u hu ↦ by rcases hu with rfl | hu'; exact fun _ ↦ h.2; exact h.1 u hu', fun h ↦ ⟨fun u hu ↦ h u (.inr hu), h w (.inl rfl) hsplit_w⟩⟩) fun _ _ ↦ rfl
  have hM0 : ℓ ^ (2 * m + 1) ≠ 0 := pow_ne_zero _ hℓ.ne_zero; change twistedHyperbolicTerm d ℓ k m 𝔫 ψ S = ((bcDetExpansion d k 𝔫 ψ S).map fun p ↦ p.1 * eichlerSelbergHypSum k 𝔫 ψ (ℓ ^ (2 * m + 1) * p.2)).sum
  rw [hind S (ℓ ^ (2 * m + 1)) hM0 hbelow_ndvd hS_nodup fun w _ hinert hdvd ↦ hinert_ne_ell w hinert ((hℓ.dvd_iff_eq (absNorm_below_prime _).ne_one).mp ((absNorm_below_prime _).dvd_of_dvd_pow hdvd)).symm]
  have hD0 : ℓ ^ (2 * m + 1) * (S.map fun w ↦ Ideal.absNorm w.asIdeal).prod ≠ 0 := mul_ne_zero hM0 (List.prod_ne_zero fun hx ↦ by obtain ⟨w, _, hw0⟩ := List.mem_map.mp hx; exact Ideal.absNorm_eq_zero_iff.not.mpr w.ne_bot hw0)
  dsimp [twistedHyperbolicTerm]; refine Finset.sum_congr (Finset.filter_congr fun ab hab ↦ ?_) fun _ _ ↦ rfl
  have hprod_ab : ab.1 * ab.2 = ℓ ^ (2 * m + 1) * (S.map fun w ↦ Ideal.absNorm w.asIdeal).prod := ((mem_hypDivisorPairs hD0).mp hab).1; have hab_ne0 : ab.1 ≠ 0 ∧ ab.2 ≠ 0 := mul_ne_zero_iff.mp (hprod_ab.symm ▸ hD0)
  have hconstruct : ∀ (L : List (HeightOneSpectrum (𝓞 (realQuadField d)))) (a b : ℕ), (L.map (New.FinPlace.below ℚ)).Nodup → (∀ w ∈ L, Ideal.absNorm w.asIdeal ≠ Ideal.absNorm (New.FinPlace.below ℚ w).asIdeal → Ideal.absNorm (New.FinPlace.below ℚ w).asIdeal ≠ ℓ) →
      (∀ w ∈ L, Ideal.absNorm w.asIdeal ≠ Ideal.absNorm (New.FinPlace.below ℚ w).asIdeal → ¬ (Ideal.absNorm (New.FinPlace.below ℚ w).asIdeal ∣ a ∧ Ideal.absNorm (New.FinPlace.below ℚ w).asIdeal ∣ b)) → a * b = ℓ ^ (2 * m + 1) * (L.map fun w ↦ Ideal.absNorm w.asIdeal).prod → ∃ 𝔞 : Ideal (𝓞 (realQuadField d)), Ideal.absNorm 𝔞 = a := fun L ↦ by
    induction L with | nil => intro a b _ _ _ hab; rw [List.map_nil, List.prod_nil, mul_one] at hab; obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow hℓ).mp ⟨b, hab.symm⟩; exact ⟨𝔭₁.asIdeal ^ i, by rw [map_pow Ideal.absNorm, h𝔭₁_norm]⟩ | cons w ws ih =>
      intro a b hnodup hne_ell hnoth hab; have hws_nodup := (List.nodup_cons.mp hnodup).2; have hws_ell : ∀ u ∈ ws, _ := fun u hu ↦ hne_ell u (by simp [hu]); have hws_noth : ∀ u ∈ ws, _ := fun u hu ↦ hnoth u (by simp [hu]); let q := Ideal.absNorm (New.FinPlace.below ℚ w).asIdeal; have hq := absNorm_below_prime (New.FinPlace.below ℚ w); rw [List.map_cons, List.prod_cons] at hab
      by_cases hsp : Ideal.absNorm w.asIdeal = q
      · rcases hq.dvd_mul.mp (⟨ℓ ^ (2 * m + 1) * (ws.map fun u ↦ Ideal.absNorm u.asIdeal).prod, by dsimp only [q] at *; rw [hab, hsp]; ring⟩ : q ∣ a * b) with ⟨a', rfl⟩ | ⟨b', rfl⟩
        · obtain ⟨𝔞', h𝔞'⟩ := ih a' b hws_nodup hws_ell (fun u hu hi ⟨d1, d2⟩ ↦ hws_noth u hu hi ⟨dvd_mul_of_dvd_right d1 _, d2⟩) (Nat.mul_left_cancel hq.pos (by dsimp only [q] at *; rw [hsp] at hab; linear_combination hab)); exact ⟨w.asIdeal * 𝔞', by rw [map_mul Ideal.absNorm, hsp, h𝔞']⟩
        · exact ih a b' hws_nodup hws_ell (fun u hu hi ⟨d1, d2⟩ ↦ hws_noth u hu hi ⟨d1, dvd_mul_of_dvd_right d2 _⟩) (Nat.mul_left_cancel hq.pos (by dsimp only [q] at *; rw [hsp] at hab; linear_combination hab))
      · have hsq := absNorm_inert_sq hd w hsp; have hqd2 : q ^ 2 ∣ a * b := ⟨ℓ ^ (2 * m + 1) * (ws.map fun u ↦ Ideal.absNorm u.asIdeal).prod, by dsimp only [q] at *; rw [hab, hsq]; ring⟩
        by_cases hqb : q ∣ b
        · obtain ⟨b', rfl⟩ := ((hq.coprime_iff_not_dvd.mpr fun h ↦ hnoth w (by simp) hsp ⟨h, hqb⟩).pow_left 2).dvd_of_dvd_mul_left hqd2; exact ih a b' hws_nodup hws_ell (fun u hu hi ⟨d1, d2⟩ ↦ hws_noth u hu hi ⟨d1, dvd_mul_of_dvd_right d2 _⟩) (Nat.mul_left_cancel (pow_pos hq.pos 2) (by dsimp only [q] at *; rw [hsq] at hab; linear_combination hab))
        · obtain ⟨a', rfl⟩ := ((hq.coprime_iff_not_dvd.mpr hqb).pow_left 2).dvd_of_dvd_mul_right hqd2; obtain ⟨𝔞', h𝔞'⟩ := ih a' b hws_nodup hws_ell (fun u hu hi ⟨d1, d2⟩ ↦ hws_noth u hu hi ⟨dvd_mul_of_dvd_right d1 _, d2⟩) (Nat.mul_left_cancel (pow_pos hq.pos 2) (by dsimp only [q] at *; rw [hsq] at hab; linear_combination hab)); exact ⟨w.asIdeal * 𝔞', by rw [map_mul Ideal.absNorm, hsq, h𝔞']⟩
  constructor
  · rintro ⟨⟨𝔞, h𝔞⟩, ⟨𝔟, h𝔟⟩⟩ w hw hinert ⟨hqa, hqb⟩; have hq := absNorm_below_prime (New.FinPlace.below ℚ w); have : Fact (Ideal.absNorm (New.FinPlace.below ℚ w).asIdeal).Prime := ⟨hq⟩; have hsq := absNorm_inert_sq hd w hinert; have h𝔞0 : 𝔞 ≠ ⊥ := fun h ↦ hab_ne0.1 (by rw [← h𝔞, h, Ideal.absNorm_bot]); have h𝔟0 : 𝔟 ≠ ⊥ := fun h ↦ hab_ne0.2 (by rw [← h𝔟, h, Ideal.absNorm_bot])
    obtain ⟨k₁, hk₁⟩ := h𝔞 ▸ inert_multiplicity_even hd w hsq 𝔞 h𝔞0; obtain ⟨k₂, hk₂⟩ := h𝔟 ▸ inert_multiplicity_even hd w hsq 𝔟 h𝔟0; have h1 := one_le_multiplicity_of_dvd hab_ne0.1 hqa; have h2 := one_le_multiplicity_of_dvd hab_ne0.2 hqb; have hsum_ge : 4 ≤ multiplicity (Ideal.absNorm (New.FinPlace.below ℚ w).asIdeal) (ab.1 * ab.2) := by rw [Nat.multiplicity_mul hab_ne0.1 hab_ne0.2]; omega
    have hD_split : ∀ L : List (HeightOneSpectrum (𝓞 (realQuadField d))), (L.map (New.FinPlace.below ℚ)).Nodup → w ∈ L → ∃ R : ℕ, R ≠ 0 ∧ ¬ Ideal.absNorm (New.FinPlace.below ℚ w).asIdeal ∣ R ∧ (L.map fun u ↦ Ideal.absNorm u.asIdeal).prod = Ideal.absNorm (New.FinPlace.below ℚ w).asIdeal ^ 2 * R := fun L ↦ by
      induction L with | nil => intro _ hmem; exact absurd hmem List.not_mem_nil | cons u us ih =>
        intro hnod hw'; rcases List.mem_cons.mp hw' with rfl | hw''
        · exact ⟨_, List.prod_ne_zero fun hx ↦ by obtain ⟨y, _, hy0⟩ := List.mem_map.mp hx; exact Ideal.absNorm_eq_zero_iff.not.mpr y.ne_bot hy0, hD_ndvd _ us hq fun y hy heq ↦ (List.nodup_cons.mp hnod).1 (List.mem_map.mpr ⟨y, hy, hbelow_eq heq⟩), by rw [List.map_cons, List.prod_cons, hsq]⟩
        · obtain ⟨R, hR0, hqR, hprodR⟩ := ih (List.nodup_cons.mp hnod).2 hw''; exact ⟨Ideal.absNorm u.asIdeal * R, mul_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr u.ne_bot) hR0, fun hdvd ↦ (hq.dvd_mul.mp hdvd).elim (fun hdvd' ↦ (List.nodup_cons.mp hnod).1 <| hbelow_eq (((absNorm_below_prime (New.FinPlace.below ℚ u)).dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow (hdvd'.trans (absNorm_dvd_below_sq hd u)))) ▸ List.mem_map.mpr ⟨w, hw'', rfl⟩) hqR, by rw [List.map_cons, List.prod_cons, hprodR]; ring⟩
    obtain ⟨R, hR0, hqR, hD_eq⟩ := hD_split S hS_nodup hw; have hcop_ell : ¬ Ideal.absNorm (New.FinPlace.below ℚ w).asIdeal ∣ ℓ ^ (2 * m + 1) := fun h ↦ hinert_ne_ell w hinert ((hℓ.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow h)).symm
    have hD_val : multiplicity (Ideal.absNorm (New.FinPlace.below ℚ w).asIdeal) (ℓ ^ (2 * m + 1) * (S.map fun u ↦ Ideal.absNorm u.asIdeal).prod) = 2 := by rw [hD_eq, show ℓ ^ (2 * m + 1) * (Ideal.absNorm (New.FinPlace.below ℚ w).asIdeal ^ 2 * R) = Ideal.absNorm (New.FinPlace.below ℚ w).asIdeal ^ 2 * (ℓ ^ (2 * m + 1) * R) by ring, Nat.multiplicity_mul (pow_ne_zero 2 hq.ne_zero) (mul_ne_zero hM0 hR0), Nat.multiplicity_prime_pow, multiplicity_eq_zero_of_not_dvd fun h ↦ (hq.dvd_mul.mp h).elim hcop_ell hqR]
    rw [hprod_ab, hD_val] at hsum_ge; omega
  · intro hnoth; exact ⟨hconstruct S ab.1 ab.2 hS_nodup (fun w _ ↦ hinert_ne_ell w) hnoth hprod_ab, hconstruct S ab.2 ab.1 hS_nodup (fun w _ ↦ hinert_ne_ell w) (fun w hw hi ⟨h1, h2⟩ ↦ hnoth w hw hi ⟨h2, h1⟩) (by rw [mul_comm]; exact hprod_ab)⟩
end Lib.HilbertGalois.Rational
