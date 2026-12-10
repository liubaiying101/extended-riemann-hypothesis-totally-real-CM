module

public import Lib.HilbertGalois.Rational.LiftChar
public import Lib.HilbertGalois.Rational.SigmaAction
public import Lib.HilbertModularForms.Eisenstein.QExpData
public import Lib.HilbertModularForms.Hecke.Operators
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Lib.HilbertModularForms.FiniteDim.FiniteDimensional
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.TypeStar

/-!
# Galois-twisted Bergman kernel and `v_ℓ(det N(γ)) = 1` vanishing

Re-exports `LiftChar` and `SigmaAction`, defines the holomorphic Galois-twisted Bergman kernel
`K_k(z₁, σ(z₂))` on `ℍ²` (`k ≥ 3` odd) and the twisted Hecke operator
`σ ∘ U_{𝔭₁}^{2m+1} · ∏_{w ∈ S} T_w` on `CuspFormsChar k 𝔫_d (ψ ∘ N)`, and proves that
`v_{𝔭₁}(det N_σ(γ)) = 2m + 1` (odd) kills ALL central and parabolic/unipotent twisted orbital
terms identically.
-/

@[expose] public section

noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.Rational

/-- One-variable weight-`k` Bergman kernel factor `((k - 1) / (4π)) · (2i / (z - w̄))^k` on `ℍ`. -/
def bergmanFactor (k : ℕ) (z w : UpperHalfPlane) : ℂ :=
  (((k : ℂ) - 1) / (4 * (Real.pi : ℂ))) *
    ((2 * Complex.I) / ((z : ℂ) - starRingEnd ℂ (w : ℂ))) ^ k

/-- Weight-`k` Bergman kernel `K_k(z₁, z₂)` on `ℍ²` for `K_d = ℚ(√d)`. -/
def bergmanKernel (d k : ℕ) (z₁ z₂ : HilbertHalfSpace (realQuadField d)) : ℂ :=
  ∏ w : InfinitePlace (realQuadField d), bergmanFactor k (z₁ w) (z₂ w)

/-- Galois-twisted Bergman kernel `K_k(z₁, σ(z₂))` on `ℍ²`. -/
def twistedBergmanKernel (d k : ℕ) (z₁ z₂ : HilbertHalfSpace (realQuadField d)) : ℂ :=
  bergmanKernel d k z₁ (sigmaHalfSpace d z₂)

/-- Twisted norm `N_σ(γ) = γ · σ(γ)` on `GL₂(K_d)`. -/
def twistedNormGL2 (d : ℕ) (γ : GL (Fin 2) (realQuadField d)) : GL (Fin 2) (realQuadField d) :=
  γ * sigmaGL2 d γ

/-- `γ ∈ GL₂(K_d)` is twisted-central if `N_σ(γ)` is a scalar matrix. -/
def IsTwistedCentral (d : ℕ) (γ : GL (Fin 2) (realQuadField d)) : Prop :=
  ∃ c : (realQuadField d)ˣ, twistedNormGL2 d γ = Matrix.GeneralLinearGroup.scalar (Fin 2) c

/-- `γ ∈ GL₂(K_d)` is twisted-parabolic if `N_σ(γ)` is non-scalar with `tr(N_σ(γ))² = 4 det(N_σ(γ))`. -/
def IsTwistedParabolic (d : ℕ) (γ : GL (Fin 2) (realQuadField d)) : Prop :=
  (Matrix.trace (twistedNormGL2 d γ : Matrix (Fin 2) (Fin 2) (realQuadField d))) ^ 2 =
      4 * ((twistedNormGL2 d γ).det : realQuadField d) ∧ ¬ IsTwistedCentral d γ

/-- `γ ∈ GL₂(K_d)` is twisted-regular if `tr(N_σ(γ))² ≠ 4 det(N_σ(γ))`. -/
def IsTwistedRegular (d : ℕ) (γ : GL (Fin 2) (realQuadField d)) : Prop :=
  (Matrix.trace (twistedNormGL2 d γ : Matrix (Fin 2) (Fin 2) (realQuadField d))) ^ 2 ≠
    4 * ((twistedNormGL2 d γ).det : realQuadField d)

/-- Product of prime Hecke operators `∏_{v ∈ S} T_v` on `AdelicFn F`. -/
def heckeWord {F : Type*} [Field F] [NumberField F] (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (S : List (HeightOneSpectrum (𝓞 F))) : AdelicFn F →ₗ[ℂ] AdelicFn F :=
  (S.map fun v ↦ heckeT k 𝔫 (primeIdeal0 v)).prod

/-- Saito–Shintani twisted test operator `σ ∘ U_{𝔭₁}^{2m+1} ∘ ∏_{w ∈ S} T_w`. -/
def twistedTestOp (d k m : ℕ) (𝔫 : (Ideal (𝓞 ℚ))⁰)
    (𝔭₁ : HeightOneSpectrum (𝓞 (realQuadField d)))
    (S : List (HeightOneSpectrum (𝓞 (realQuadField d)))) :
    AdelicFn (realQuadField d) →ₗ[ℂ] AdelicFn (realQuadField d) :=
  (sigmaAction d).comp
    (((heckeU (k : ℤ) (liftLevel d 𝔫) (primeIdeal0 𝔭₁)) ^ (2 * m + 1)).comp
      (heckeWord (k : ℤ) (liftLevel d 𝔫) S))

/-- Trace of an endomorphism restricted to a finite-dimensional submodule `W` (`0` if not invariant). -/
def restrictTrace {V : Type*} [AddCommGroup V] [Module ℂ V]
    (W : Submodule ℂ V) [FiniteDimensional ℂ W] (T : V →ₗ[ℂ] V) : ℂ :=
  open Classical in
  if h : ∀ f ∈ W, T f ∈ W then LinearMap.trace ℂ W (T.restrict h) else 0

/-- Trace `Tr(σ ∘ U_{𝔭₁}^{2m+1} · ∏_{w ∈ S} T_w | S_k(𝔫_d, ψ ∘ N))` on cusp forms over `K_d`. -/
def twistedCuspTrace (d k m : ℕ) [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (𝔭₁ : HeightOneSpectrum (𝓞 (realQuadField d)))
    (S : List (HeightOneSpectrum (𝓞 (realQuadField d)))) : ℂ :=
  restrictTrace (CuspFormsChar (k : ℤ) (liftLevel d 𝔫) (liftChar d 𝔫 ψ))
    (twistedTestOp d k m 𝔫 𝔭₁ S)

/-- `twistedTestOp` preserves `CuspFormsChar k 𝔫_d (ψ ∘ N)`. -/
theorem twistedTestOp_mem_cuspFormsChar {d k m : ℕ} (hd : d.Prime)
    [NumberField.IsTotallyReal (realQuadField d)] (𝔫 : (Ideal (𝓞 ℚ))⁰)
    (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) (𝔭₁ : HeightOneSpectrum (𝓞 (realQuadField d)))
    (S : List (HeightOneSpectrum (𝓞 (realQuadField d)))) {f : AdelicFn (realQuadField d)}
    (hf : f ∈ CuspFormsChar (k : ℤ) (liftLevel d 𝔫) (liftChar d 𝔫 ψ)) :
    twistedTestOp d k m 𝔫 𝔭₁ S f ∈ CuspFormsChar (k : ℤ) (liftLevel d 𝔫) (liftChar d 𝔫 ψ) := by
  have hword : ∀ (L : List (HeightOneSpectrum (𝓞 (realQuadField d)))) {g : AdelicFn (realQuadField d)},
      g ∈ CuspFormsChar (k : ℤ) (liftLevel d 𝔫) (liftChar d 𝔫 ψ) →
      heckeWord (k : ℤ) (liftLevel d 𝔫) L g ∈ CuspFormsChar (k : ℤ) (liftLevel d 𝔫) (liftChar d 𝔫 ψ) := by
    intro L
    induction L with
    | nil => intro g hg; simpa [heckeWord] using hg
    | cons v vs ih => intro g hg; simpa [heckeWord, List.prod_cons] using heckeT_mem_CuspFormsChar (ih hg)
  have hpow : ∀ (n : ℕ) {g : AdelicFn (realQuadField d)},
      g ∈ CuspFormsChar (k : ℤ) (liftLevel d 𝔫) (liftChar d 𝔫 ψ) →
      ((heckeU (k : ℤ) (liftLevel d 𝔫) (primeIdeal0 𝔭₁)) ^ n) g ∈
        CuspFormsChar (k : ℤ) (liftLevel d 𝔫) (liftChar d 𝔫 ψ) := by
    intro n
    induction n with
    | zero => intro g hg; simpa using hg
    | succ n ih => intro g hg; simpa [pow_succ'] using heckeU_mem_CuspFormsChar (ih hg)
  exact sigmaAction_mem_cuspFormsChar hd 𝔫 ψ (hpow (2 * m + 1) (hword S hf))

/-- **Parity obstruction:** odd `v_{𝔭₁}(det N_σ(γ)) = 2m + 1` kills ALL central and parabolic terms. -/
theorem not_central_or_parabolic_of_odd_det_val {d m : ℕ}
    (𝔭₁ : HeightOneSpectrum (𝓞 (realQuadField d))) (γ : GL (Fin 2) (realQuadField d))
    (hval : 𝔭₁.valuation (realQuadField d) ((twistedNormGL2 d γ).det : realQuadField d) =
      WithZero.exp (-(2 * m + 1 : ℤ))) :
    ¬ IsTwistedCentral d γ ∧ ¬ IsTwistedParabolic d γ ∧ IsTwistedRegular d γ := by
  have hreg : IsTwistedRegular d γ := by
    intro htr
    set t := Matrix.trace (twistedNormGL2 d γ : Matrix (Fin 2) (Fin 2) (realQuadField d))
    have ht0 : t ≠ 0 := by
      intro h0
      have h4 : (4 : realQuadField d) * ((twistedNormGL2 d γ).det : realQuadField d) = 0 := by
        simpa [t, h0] using htr.symm
      rcases mul_eq_zero.mp h4 with h40 | hd0
      · norm_num at h40
      · exact (twistedNormGL2 d γ).det.ne_zero hd0
    have hv20 : 𝔭₁.valuation (realQuadField d) (2 : realQuadField d) ≠ 0 :=
      (𝔭₁.valuation (realQuadField d)).ne_zero_iff.mpr (by norm_num)
    have hv := congrArg (fun x ↦ WithZero.log (𝔭₁.valuation (realQuadField d) x)) htr
    have h4 : (4 : realQuadField d) = (2 : realQuadField d) ^ 2 := by norm_num
    rw [map_pow, WithZero.log_pow, h4, map_mul, map_pow, hval,
      WithZero.log_mul (pow_ne_zero 2 hv20) WithZero.exp_ne_zero, WithZero.log_pow,
      WithZero.log_exp, nsmul_eq_mul, nsmul_eq_mul] at hv
    omega
  refine ⟨?_, fun hp ↦ hreg hp.1, hreg⟩
  rintro ⟨c, hc⟩
  apply hreg
  change (Matrix.trace (twistedNormGL2 d γ : Matrix (Fin 2) (Fin 2) (realQuadField d))) ^ 2 =
    4 * ((twistedNormGL2 d γ).det : realQuadField d)
  rw [hc]; simp [Matrix.trace, Matrix.scalar_apply, Matrix.GeneralLinearGroup.det_scalar]; ring

/-- Matrices `γ` with `v_{𝔭₁}(det γ) = 2m + 1` and `v_{σ(𝔭₁)}(det γ) = 0` satisfy
`v_{𝔭₁}(det N_σ(γ)) = 2m + 1` (odd), killing all central and parabolic twisted orbits. -/
theorem twistedNorm_det_odd_val_of_U_pow {d ℓ m : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    (hℓ : ℓ.Prime) (hℓ_ne : ℓ ≠ d) (𝔭₁ : HeightOneSpectrum (𝓞 (realQuadField d)))
    (h𝔭₁ : (ℓ : 𝓞 (realQuadField d)) ∈ 𝔭₁.asIdeal)
    (hsplit : New.FinPlace.comap (quadGalAut d).toRingHom 𝔭₁ ≠ 𝔭₁)
    (γ : GL (Fin 2) (realQuadField d))
    (hdet₁ : 𝔭₁.valuation (realQuadField d) (γ.det : realQuadField d) =
      WithZero.exp (-(2 * m + 1 : ℤ)))
    (hdet₂ : (New.FinPlace.comap (quadGalAut d).toRingHom 𝔭₁).valuation (realQuadField d)
      (γ.det : realQuadField d) = 1) :
    𝔭₁.valuation (realQuadField d) ((twistedNormGL2 d γ).det : realQuadField d) =
      WithZero.exp (-(2 * m + 1 : ℤ)) := by
  let _ := hd; let _ := hd8; let _ := hℓ; let _ := hℓ_ne; let _ := h𝔭₁; let _ := hsplit
  have hval_σ : 𝔭₁.valuation (realQuadField d) (quadGalAut d (γ.det : realQuadField d)) = 1 := by
    rw [← 𝔭₁.valuedAdicCompletion_eq_valuation']
    change Valued.v (algebraMap (realQuadField d) (𝔭₁.adicCompletion (realQuadField d))
      ((quadGalAut d).toRingHom (γ.det : realQuadField d))) = 1
    rw [← New.locMap_algebraMap (quadGalAut d).toRingHom rfl (γ.det : realQuadField d),
      New.v_locMap_eq_of_surjective (quadGalAut d).toRingHom rfl (quadGalAut d).surjective]
    exact (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' _ _).trans hdet₂
  have hdet_eq : ((twistedNormGL2 d γ).det : realQuadField d) =
      (γ.det : realQuadField d) * quadGalAut d (γ.det : realQuadField d) := by
    rw [twistedNormGL2, map_mul, Units.val_mul]; congr 1
    change ((quadGalAut d).toRingHom.mapMatrix (γ : Matrix (Fin 2) (Fin 2) (realQuadField d))).det =
      quadGalAut d (γ.det : realQuadField d)
    rw [← RingHom.map_det]; rfl
  rw [hdet_eq, map_mul, hdet₁, hval_σ, mul_one]

end Lib.HilbertGalois.Rational
