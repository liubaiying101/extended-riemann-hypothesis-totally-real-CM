module

public import Lib.BrumerStark.Galois.DirichletRecip
public import Lib.BrumerStark.Galois.PrimitiveEigenvector
public import Lib.BrumerStark.Interface.OrdinaryHilbertGaloisRepDatum
public import Lib.HilbertModularForms.Eisenstein.QExpData
public import Lib.HilbertModularForms.Hecke.Operators
public import Lib.HilbertModularForms.Hecke.QExpCompat
import Lib.BrumerStark.Galois.DetCyclotomic
import Lib.BrumerStark.Galois.DirichletConst
import Lib.BrumerStark.Galois.LocalNormProd
import Lib.BrumerStark.Galois.TameLocalArtin
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Order.Interval.Finset.Box
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Tactic.Lemma

/-!
# Irreducibility of Ordinary Hilbert Modular Galois Representations

Proves `irreducible_of_ordinary_eigenform` for all primes `ℓ` (including `ℓ = 2`), all totally
real fields `F` (`[F : ℚ] ≥ 1`), and all odd parallel weights `k ≥ 3`, without `p`-adic Hodge
theory: if `ρ` were reducible over `FractionRing O'`, primitive eigenvector characters `χ₁, χ₂`
satisfy `χ₁ = 1 ∨ χ₂ = 1` on `I_v` for each `v ∣ ℓ`, forcing a uniform Dirichlet exponent via
`exists_dirichlet_unit_prod_eq_one_of_local_cyc` and `dirichlet_const_of_isTotallyReal`, so `χ₁` or
`χ₂` has finite order globally, contradicting the Siegel coefficient bound `k / 2 < k - 1` for
`k ≥ 3`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertModularForms
  TauCeti.GlobalNumberFields
open scoped NumberField Matrix nonZeroDivisors

namespace Lib.BrumerStark.Galois

/-- There exist primes of `𝓞 F` of arbitrarily large absolute norm not dividing a given nonzero ideal. -/
private lemma exists_prime_absNorm_gt_and_not_dvd {F : Type} [Field F] [NumberField F]
    (B : ℝ) (𝔞 : (Ideal (𝓞 F))⁰) :
    ∃ v : New.FinPlace F, ¬ v.asIdeal ∣ 𝔞.1 ∧ B < (Ideal.absNorm v.asIdeal : ℝ) := by
  let N₀ : ℕ := max (Nat.ceil B) (Ideal.absNorm 𝔞.1) + 1
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes N₀
  have hnorm_p : Ideal.absNorm (Ideal.span {(p : 𝓞 F)}) = p ^ Module.finrank ℤ (𝓞 F) := by
    rw [Ideal.absNorm_span_singleton, show (p : 𝓞 F) = algebraMap ℤ (𝓞 F) (p : ℤ) by simp,
      Algebra.norm_algebraMap, Int.natAbs_pow, Int.natAbs_natCast]
  have hp_ne_top : Ideal.span {(p : 𝓞 F)} ≠ ⊤ := by
    intro htop
    have h1 := congrArg Ideal.absNorm htop
    rw [Ideal.absNorm_top, hnorm_p] at h1
    have hpos : 0 < Module.finrank ℤ (𝓞 F) := Module.finrank_pos
    have hgt : 1 < p ^ Module.finrank ℤ (𝓞 F) := one_lt_pow₀ hp_prime.one_lt hpos.ne'
    omega
  obtain ⟨m, hm_max, hm_le⟩ := Ideal.exists_le_maximal (Ideal.span {(p : 𝓞 F)}) hp_ne_top
  have hp_mem : (p : 𝓞 F) ∈ m := hm_le (Ideal.subset_span rfl)
  have hm_ne_bot : m ≠ ⊥ := fun hbot ↦ by
    rw [hbot, Ideal.mem_bot] at hp_mem
    exact hp_prime.ne_zero (Nat.cast_eq_zero.mp hp_mem)
  let v : New.FinPlace F := ⟨m, hm_max.isPrime, hm_ne_bot⟩
  have hv_absNorm_ge : p ≤ Ideal.absNorm v.asIdeal := by
    have hdvd_pow : Ideal.absNorm v.asIdeal ∣ p ^ Module.finrank ℤ (𝓞 F) := by
      rw [← hnorm_p]; exact Ideal.absNorm_dvd_absNorm_of_le hm_le
    have hne1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h1 ↦
      hm_max.ne_top (Ideal.absNorm_eq_one_iff.mp h1)
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp_prime).mp hdvd_pow
    have hk0 : k ≠ 0 := fun h0 ↦ hne1 (by simp [hk, h0])
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right hp_prime.pos (Nat.pos_of_ne_zero hk0)
      _ = Ideal.absNorm v.asIdeal := hk.symm
  refine ⟨v, fun hdvd ↦ ?_, ?_⟩
  · have hda : Ideal.absNorm v.asIdeal ∣ Ideal.absNorm 𝔞.1 :=
      Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdvd)
    have hpos : 0 < Ideal.absNorm 𝔞.1 :=
      Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (by
        simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔞.2))
    have hle : Ideal.absNorm v.asIdeal ≤ Ideal.absNorm 𝔞.1 := Nat.le_of_dvd hpos hda
    have : Ideal.absNorm 𝔞.1 < p := by omega
    omega
  · have hB : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
    have hlt : (Nat.ceil B : ℝ) < (p : ℝ) := by exact_mod_cast (show Nat.ceil B < p by omega)
    have hle : (p : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) := by exact_mod_cast hv_absNorm_ge
    linarith

/-- If `χ` has finite order and `ρ` matches an eigenform `f` of weight `k ≥ 3` obeying the Siegel
bound `‖c(𝔪, f)‖ ≤ C · (N 𝔪)^{k/2}`, we obtain a contradiction. -/
private lemma false_of_finite_order_char {ℓ : ℕ} [Fact ℓ.Prime]
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]
    {k : ℕ} (hk : 3 ≤ k) {𝔫 : (Ideal (𝓞 F))⁰}
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    (ι : O' →+* ℂ)
    {ψ : NarrowRayClassGroup 𝔫 →* O'ˣ}
    {f : AdelicFn F} (hf : f ∈ CuspFormsChar (k : ℤ) 𝔫 ((Units.map ι.toMonoidHom).comp ψ))
    (hf0 : f ≠ 0) (a : HeightOneSpectrum (𝓞 F) → O')
    (ha : ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 →
      heckeT (k : ℤ) 𝔫 (primeIdeal0 v) f = ι (a v) • f)
    {ρ : Gal(New.Ω/F) →* GL (Fin 2) O'}
    (htrace : ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 → (ℓ : 𝓞 F) ∉ v.asIdeal →
      ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A v →
        ∀ σ : Gal(New.Ω/F), New.IsFrob A (Ideal.absNorm v.asIdeal) σ →
          Matrix.trace (ρ σ : Matrix (Fin 2) (Fin 2) O') = a v)
    (hdet : ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 → (ℓ : 𝓞 F) ∉ v.asIdeal →
      ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A v →
        ∀ σ : Gal(New.Ω/F), New.IsFrob A (Ideal.absNorm v.asIdeal) σ →
          (ρ σ : Matrix (Fin 2) (Fin 2) O').det =
            charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : O') ^ (k - 1))
    (hSiegel : ∀ (P : PolarizationData F), ∃ C : ℝ, 0 ≤ C ∧ ∀ 𝔪 : (Ideal (𝓞 F))⁰,
      ‖(qExp P (k : ℤ) f).coeff 𝔪‖ ≤ C * (Ideal.absNorm 𝔪.1 : ℝ) ^ (((k : ℤ) : ℝ) / 2))
    {χ χ' : Gal(New.Ω/F) →* O'ˣ}
    (htr : ∀ g, Matrix.trace (ρ g : Matrix (Fin 2) (Fin 2) O') = (χ g : O') + (χ' g : O'))
    (hdt : ∀ g, (ρ g : Matrix (Fin 2) (Fin 2) O').det = (χ g : O') * (χ' g : O'))
    {N₀ : ℕ} (hN₀ : 0 < N₀) (hfin : ∀ g : Gal(New.Ω/F), χ g ^ N₀ = 1) : False := by
  classical
  obtain ⟨P⟩ := (inferInstance : Nonempty (PolarizationData F))
  have hq_ne : qExp P (k : ℤ) f ≠ 0 := fun h0 ↦ hf0 <| by
    have hq0 : qExp P (k : ℤ) (0 : AdelicFn F) = 0 := (qExpLinear P (k : ℤ)).map_zero
    exact qExp_injOn P (k : ℤ) 𝔫 (ModularFormsChar_le _ _ _ hf.1) (ModularForms _ _).zero_mem (h0.trans hq0.symm)
  obtain ⟨𝔪₀, h𝔪₀⟩ : ∃ 𝔪₀ : (Ideal (𝓞 F))⁰, (qExp P (k : ℤ) f).coeff 𝔪₀ ≠ 0 := by
    by_contra! hall
    apply hq_ne; ext 𝔪
    · exact hall 𝔪
    · exact const_eq_zero_of_mem_CuspForms P (CuspFormsChar_le_CuspForms _ _ _ hf) 𝔪
  set c₀ : ℂ := (qExp P (k : ℤ) f).coeff 𝔪₀
  have hc₀_pos : 0 < ‖c₀‖ := norm_pos_iff.mpr h𝔪₀
  obtain ⟨C, hC0, hC⟩ := hSiegel P
  let ℓ_id : (Ideal (𝓞 F))⁰ := ⟨Ideal.span {(ℓ : 𝓞 F)}, mem_nonZeroDivisors_of_ne_zero fun h0 ↦ by
    have : (ℓ : 𝓞 F) = 0 := Ideal.span_singleton_eq_bot.mp (by simpa [Ideal.zero_eq_bot] using h0)
    exact (Fact.out : ℓ.Prime).ne_zero (Nat.cast_eq_zero.mp this)⟩
  let R : ℝ := (2 * (C * (Ideal.absNorm 𝔪₀.1 : ℝ) ^ ((k : ℝ) / 2)) / ‖c₀‖) + 2
  obtain ⟨v, hv_ndvd, hv_gt⟩ := exists_prime_absNorm_gt_and_not_dvd (R ^ 2 + 2) (𝔪₀ * 𝔫 * ℓ_id)
  have hv_𝔪₀ : ¬ v.asIdeal ∣ 𝔪₀.1 := fun h ↦ hv_ndvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _)
  have hv_𝔫 : ¬ v.asIdeal ∣ 𝔫.1 := fun h ↦ hv_ndvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
  have hv_ℓ : (ℓ : 𝓞 F) ∉ v.asIdeal := fun h ↦ hv_ndvd <|
    dvd_mul_of_dvd_right (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem v.asIdeal).mpr h)) _
  obtain ⟨σ, hσ⟩ := v.isPlaceOver_placeOver.exists_isFrob Gal(New.Ω/F)
  have hnorm_χ : ‖ι (χ σ : O')‖ = 1 := by
    have hp : ‖ι (χ σ : O')‖ ^ N₀ = 1 := by
      rw [← norm_pow, ← map_pow, ← Units.val_pow_eq_pow_val, hfin σ, Units.val_one, map_one, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN₀.ne').mp hp
  have hnorm_ψ : ‖ι (charOnIdeal ψ v.asIdeal)‖ = 1 := by
    have hcop : v.asIdeal ∈ integralIdealsPrimeTo (narrowRayModulus 𝔫) :=
      mem_integralIdealsPrimeTo_of_not_dvd (𝔮 := primeIdeal0 v) v.isPrime hv_𝔫
    have hch : charOnIdeal ψ v.asIdeal = (ψ (idealClass (narrowRayModulus 𝔫) ⟨v.asIdeal, hcop⟩) : O') := by
      simp [charOnIdeal, hcop]
    let _ : Fintype (NarrowRayClassGroup 𝔫) := Fintype.ofFinite _
    have hp : ‖ι (charOnIdeal ψ v.asIdeal)‖ ^ Fintype.card (NarrowRayClassGroup 𝔫) = 1 := by
      rw [← norm_pow, ← map_pow, hch, ← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one,
        map_one, Units.val_one, map_one, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_pos.ne').mp hp
  have hnorm_χ' : ‖ι (χ' σ : O')‖ = (v.q : ℝ) ^ (k - 1) := by
    have hmul : ι (χ σ : O') * ι (χ' σ : O') =
        ι (charOnIdeal ψ v.asIdeal) * ((v.q : ℂ) ^ (k - 1)) := by
      rw [← map_mul, ← hdt σ, hdet v hv_𝔫 hv_ℓ _ v.isPlaceOver_placeOver σ hσ, map_mul, map_pow,
        map_natCast]
    have hnm := congrArg norm hmul
    rw [norm_mul, norm_mul, hnorm_χ, hnorm_ψ, one_mul, one_mul, norm_pow, Complex.norm_natCast] at hnm
    exact hnm
  have hlow : (v.q : ℝ) ^ (k - 1) - 1 ≤ ‖ι (a v)‖ := by
    have hav : ι (a v) = ι (χ σ : O') + ι (χ' σ : O') := by
      rw [← htrace v hv_𝔫 hv_ℓ _ v.isPlaceOver_placeOver σ hσ, htr σ, map_add]
    rw [hav, ← hnorm_χ', ← hnorm_χ]
    have htri := norm_sub_le (ι (χ σ : O') + ι (χ' σ : O')) (ι (χ σ : O'))
    rw [add_sub_cancel_left] at htri; linarith
  have hhecke : ι (a v) * c₀ = (qExp P (k : ℤ) f).coeff (𝔪₀ * primeIdeal0 v) := by
    have hq := qExp_heckeT P (by omega : (1 : ℤ) ≤ (k : ℤ)) (𝔮 := primeIdeal0 v) v.isPrime hf.1
    rw [ha v hv_𝔫] at hq
    have hsmul : qExp P (k : ℤ) (ι (a v) • f) = ι (a v) • qExp P (k : ℤ) f :=
      (qExpLinear P (k : ℤ)).map_smul (ι (a v)) ⟨f, ModularForms_le_holomorphic _ _ (ModularFormsChar_le _ _ _ hf.1)⟩
    rw [hsmul] at hq
    have hcoeff := congrArg (fun g : QExpansion F ℂ ↦ g.coeff 𝔪₀) hq
    simpa [QExpansion.coeff, heckeQ, hv_𝔪₀, c₀] using hcoeff
  have hup : ‖ι (a v)‖ * ‖c₀‖ ≤ C * (Ideal.absNorm 𝔪₀.1 : ℝ) ^ ((k : ℝ) / 2) * (v.q : ℝ) ^ ((k : ℝ) / 2) := by
    rw [← norm_mul, hhecke]
    calc ‖(qExp P (k : ℤ) f).coeff (𝔪₀ * primeIdeal0 v)‖
        ≤ C * (Ideal.absNorm (𝔪₀ * primeIdeal0 v).1 : ℝ) ^ (((k : ℤ) : ℝ) / 2) := hC _
      _ = C * ((Ideal.absNorm 𝔪₀.1 : ℝ) * (v.q : ℝ)) ^ ((k : ℝ) / 2) := by
          simp [map_mul, New.FinPlace.q, primeIdeal0]
      _ = C * (Ideal.absNorm 𝔪₀.1 : ℝ) ^ ((k : ℝ) / 2) * (v.q : ℝ) ^ ((k : ℝ) / 2) := by
          rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), mul_assoc]
  set q : ℝ := (v.q : ℝ)
  have hR_pos : 0 < R := by positivity
  have hq_gt : R ^ 2 + 2 < q := by simpa [q, New.FinPlace.q] using hv_gt
  have hq_ge2 : (2 : ℝ) ≤ q := by nlinarith
  have hq_pos : (0 : ℝ) < q := by linarith
  have hhalf : q ^ (k - 1) / 2 ≤ q ^ (k - 1) - 1 := by
    have hpow2 : (2 : ℝ) ≤ q ^ (k - 1) :=
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ q ^ 1 := pow_le_pow_left₀ (by norm_num) hq_ge2 1
        _ ≤ q ^ (k - 1) := pow_le_pow_right₀ (by linarith) (by omega)
    linarith
  have hR_lt_sqrt : R < q ^ ((1 : ℝ) / 2) := by
    have h1 : R ^ 2 < q := by linarith
    have h2 : (R ^ 2) ^ ((1 : ℝ) / 2) < q ^ ((1 : ℝ) / 2) :=
      Real.rpow_lt_rpow (sq_nonneg R) h1 (by norm_num)
    rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR_pos.le,
      show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at h2
    exact h2
  have hpow_split : q ^ ((k : ℝ) / 2) * q ^ ((1 : ℝ) / 2) ≤ q ^ (k - 1) := by
    rw [← Real.rpow_add hq_pos, ← Real.rpow_natCast q (k - 1)]
    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
    have hk' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; linarith
  have hC_lt : C * (Ideal.absNorm 𝔪₀.1 : ℝ) ^ ((k : ℝ) / 2) / ‖c₀‖ < R / 2 := by
    dsimp only [R]; ring_nf; linarith
  have hstrict : C * (Ideal.absNorm 𝔪₀.1 : ℝ) ^ ((k : ℝ) / 2) * q ^ ((k : ℝ) / 2) <
      (q ^ (k - 1) - 1) * ‖c₀‖ := by
    have h1 : C * (Ideal.absNorm 𝔪₀.1 : ℝ) ^ ((k : ℝ) / 2) < (R / 2) * ‖c₀‖ :=
      (div_lt_iff₀ hc₀_pos).mp hC_lt
    have h2 : C * (Ideal.absNorm 𝔪₀.1 : ℝ) ^ ((k : ℝ) / 2) * q ^ ((k : ℝ) / 2) <
        ((R / 2) * ‖c₀‖) * q ^ ((k : ℝ) / 2) :=
      mul_lt_mul_of_pos_right h1 (Real.rpow_pos_of_pos hq_pos _)
    have h3 : (R / 2) * q ^ ((k : ℝ) / 2) ≤ q ^ (k - 1) / 2 := by
      have := mul_le_mul_of_nonneg_left hR_lt_sqrt.le (Real.rpow_pos_of_pos hq_pos ((k : ℝ) / 2)).le
      linarith
    have h4 : ((R / 2) * ‖c₀‖) * q ^ ((k : ℝ) / 2) ≤ (q ^ (k - 1) / 2) * ‖c₀‖ := by nlinarith
    have h5 : (q ^ (k - 1) / 2) * ‖c₀‖ ≤ (q ^ (k - 1) - 1) * ‖c₀‖ :=
      mul_le_mul_of_nonneg_right hhalf hc₀_pos.le
    linarith
  have hcomb : (q ^ (k - 1) - 1) * ‖c₀‖ ≤ ‖ι (a v)‖ * ‖c₀‖ :=
    mul_le_mul_of_nonneg_right hlow hc₀_pos.le
  linarith

/-- **Fork G3 (Elementary irreducibility):** any `ℓ`-ordinary Galois representation `ρ` attached to
a nonzero cuspidal eigenform of parallel weight `k ≥ 3` over a totally real field `F` is irreducible
over `FractionRing O'` (for ALL primes `ℓ`, including `ℓ = 2`, and ALL `[F : ℚ] ≥ 1`). -/
theorem irreducible_of_ordinary_eigenform {ℓ : ℕ} [Fact ℓ.Prime]
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]
    {k : ℕ} (hk : 3 ≤ k) {𝔫 : (Ideal (𝓞 F))⁰}
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    (ι : O' →+* ℂ)
    {ψ : NarrowRayClassGroup 𝔫 →* O'ˣ}
    {f : AdelicFn F} (hf : f ∈ CuspFormsChar (k : ℤ) 𝔫 ((Units.map ι.toMonoidHom).comp ψ))
    (hf0 : f ≠ 0) (a : HeightOneSpectrum (𝓞 F) → O')
    (ha : ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 →
      heckeT (k : ℤ) 𝔫 (primeIdeal0 v) f = ι (a v) • f)
    (ρ : Gal(New.Ω/F) →* GL (Fin 2) O')
    (hcont : IsAdicContinuousRep ρ)
    (hunram : ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 → (ℓ : 𝓞 F) ∉ v.asIdeal →
      ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A v →
        ∀ g ∈ New.inertiaGroup Gal(New.Ω/F) A, ρ g = 1)
    (htrace : ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 → (ℓ : 𝓞 F) ∉ v.asIdeal →
      ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A v →
        ∀ σ : Gal(New.Ω/F), New.IsFrob A (Ideal.absNorm v.asIdeal) σ →
          Matrix.trace (ρ σ : Matrix (Fin 2) (Fin 2) O') = a v)
    (hdet : ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 → (ℓ : 𝓞 F) ∉ v.asIdeal →
      ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A v →
        ∀ σ : Gal(New.Ω/F), New.IsFrob A (Ideal.absNorm v.asIdeal) σ →
          (ρ σ : Matrix (Fin 2) (Fin 2) O').det =
            charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : O') ^ (k - 1))
    (hord : ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal →
      ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A v →
        ∃ (u : O') (M : GL (Fin 2) (FractionRing O')),
          IsOrdinaryBasisAt ρ A (Ideal.absNorm v.asIdeal) u M)
    (hSiegel : ∀ (P : PolarizationData F), ∃ C : ℝ, 0 ≤ C ∧ ∀ 𝔪 : (Ideal (𝓞 F))⁰,
      ‖(qExp P (k : ℤ) f).coeff 𝔪‖ ≤ C * (Ideal.absNorm 𝔪.1 : ℝ) ^ (((k : ℤ) : ℝ) / 2)) :
    ∀ w : Fin 2 → FractionRing O', w ≠ 0 →
      ∃ g : Gal(New.Ω/F), ∀ c : FractionRing O', repMatrixK ρ g *ᵥ w ≠ c • w := by
  classical
  intro w hw0
  by_contra hred
  push Not at hred
  obtain ⟨χ₁, χ₂, hχ₁_cont, hχ₂_cont, htr_χ, hdet_χ, hone_χ, -⟩ :=
    exists_primitive_eigenvector_chars hcont hw0 hred
  obtain ⟨hM_pos, hdet_pow⟩ := det_pow_eq_cyclotomic hcont hdet
  set M : ℕ := Nat.card (NarrowRayClassGroup 𝔫)
  -- At each `v ∣ ℓ`, ordinarity forces `χ₁ = 1` or `χ₂ = 1` on `I_{placeOver v}`
  have h_dich : ∀ v : New.FinPlace F, (ℓ : 𝓞 F) ∈ v.asIdeal →
      (∀ g ∈ New.inertiaGroup Gal(New.Ω/F) (New.placeOver v), χ₁ g = 1) ∨
      (∀ g ∈ New.inertiaGroup Gal(New.Ω/F) (New.placeOver v), χ₂ g = 1) := fun v hv ↦ by
    obtain ⟨u, Mat, hMat⟩ := hord v hv (New.placeOver v) v.isPlaceOver_placeOver
    let I := New.inertiaGroup Gal(New.Ω/F) (New.placeOver v)
    have hpoint : ∀ g : I, g ∈ (χ₁.comp I.subtype).ker ∨ g ∈ (χ₂.comp I.subtype).ker := fun g ↦ by
      have hgD : g.1 ∈ New.decompGroup Gal(New.Ω/F) (New.placeOver v) := g.2.mem_decompGroup
      set X : Matrix (Fin 2) (Fin 2) (FractionRing O') := conjByGL Mat (repMatrixK ρ g.1)
      obtain ⟨h10, h11, -⟩ := hMat g.1 hgD
      have h10' : X 1 0 = 0 := h10
      have h11' : X 1 1 = 1 := h11 g.2
      have htrX : Matrix.trace X = Matrix.trace (repMatrixK ρ g.1) := by
        simp [X, conjByGL, Matrix.trace_mul_cycle]
      have hdetX : X.det = (repMatrixK ρ g.1).det := by
        have h1 : (((Mat⁻¹ : GL (Fin 2) (FractionRing O')) :
            Matrix (Fin 2) (Fin 2) (FractionRing O'))).det *
            (Mat : Matrix (Fin 2) (Fin 2) (FractionRing O')).det = 1 := by
          rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]
        simp only [X, conjByGL, Matrix.det_mul]; rw [mul_right_comm, h1, one_mul]
      have htr_eq : Matrix.trace (repMatrixK ρ g.1) = X 0 0 + 1 := by
        rw [← htrX, Matrix.trace_fin_two, h11']
      have hdet_eq : (repMatrixK ρ g.1).det = X 0 0 := by
        rw [← hdetX, Matrix.det_fin_two, h10', h11', mul_one, mul_zero, sub_zero]
      have hrelK : (repMatrixK ρ g.1).det + 1 = Matrix.trace (repMatrixK ρ g.1) := by
        rw [htr_eq, hdet_eq]
      have hrel : (ρ g.1 : Matrix (Fin 2) (Fin 2) O').det + 1 =
          Matrix.trace (ρ g.1 : Matrix (Fin 2) (Fin 2) O') :=
        IsFractionRing.injective O' (FractionRing O') (by
          simpa [repMatrixK, Matrix.trace_fin_two, Matrix.det_fin_two] using hrelK)
      have hprod0 : ((χ₁ g.1 : O') - 1) * ((χ₂ g.1 : O') - 1) = 0 := by
        rw [hdet_χ g.1, htr_χ g.1] at hrel; linear_combination hrel
      rcases mul_eq_zero.mp hprod0 with h1 | h2
      · exact Or.inl (Units.ext (sub_eq_zero.mp h1))
      · exact Or.inr (Units.ext (sub_eq_zero.mp h2))
    rcases eq_top_or_eq_top_of_union _ _ hpoint with h1 | h2
    · exact Or.inl fun g hg ↦ MonoidHom.mem_ker.mp
        (show (⟨g, hg⟩ : I) ∈ (χ₁.comp I.subtype).ker by rw [h1]; trivial)
    · exact Or.inr fun g hg ↦ MonoidHom.mem_ker.mp
        (show (⟨g, hg⟩ : I) ∈ (χ₂.comp I.subtype).ker by rw [h2]; trivial)
  obtain ⟨ιp⟩ := nonempty_complex_ringEquiv_padicAlgCl ℓ
  let S_tame : Finset (New.FinPlace F) :=
    (Ideal.finite_factors (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2)).toFinset.filter
      fun v ↦ (ℓ : 𝓞 F) ∉ v.asIdeal
  have hStame : ∀ v ∈ S_tame, (ℓ : 𝓞 F) ∉ v.asIdeal := fun v hv ↦ (Finset.mem_filter.mp hv).2
  have hunr_χ : ∀ v : New.FinPlace F, (ℓ : 𝓞 F) ∉ v.asIdeal → v ∉ S_tame →
      ∀ A : New.ClosurePlace, New.IsPlaceOver A v →
        ∀ g ∈ New.inertiaGroup Gal(New.Ω/F) A, χ₁ g = 1 ∧ χ₂ g = 1 := fun v hvℓ hvt A hA g hg ↦ by
    have hv𝔫 : ¬ v.asIdeal ∣ 𝔫.1 := fun hd ↦ hvt (Finset.mem_filter.mpr
      ⟨(Set.Finite.mem_toFinset _).mpr hd, hvℓ⟩)
    exact hone_χ g (hunram v hv𝔫 hvℓ A hA g hg)
  let wExp : New.FinPlace F → ℕ := fun v ↦
    if ∀ g ∈ New.inertiaGroup Gal(New.Ω/F) (New.placeOver v), χ₁ g = 1 then 0 else k - 1
  obtain ⟨N, hN_pos, hprod⟩ := exists_dirichlet_unit_prod_eq_one_of_local_cyc ιp hχ₁_cont S_tame hStame
    (fun v hvℓ hvt A hA g hg ↦ (hunr_χ v hvℓ hvt A hA g hg).1) hM_pos wExp fun v hvℓ g hg ↦ by
      dsimp only [wExp]
      split_ifs with h1
      · rw [h1 g hg, Units.val_one, one_pow, zero_mul, pow_zero, map_one]
      · have h2 : ∀ g' ∈ New.inertiaGroup Gal(New.Ω/F) (New.placeOver v), χ₂ g' = 1 :=
          (h_dich v hvℓ).resolve_left h1
        have hdet_eq : (χ₁ g : O') = (ρ g : Matrix (Fin 2) (Fin 2) O').det := by
          rw [hdet_χ g, h2 g hg, Units.val_one, mul_one]
        rw [hdet_eq, hdet_pow g]
  have hconst := dirichlet_const_of_isTotallyReal
    (fun σ : F →+* ℂ ↦ (wExp (New.placeOfEmb (ιp.toRingHom.comp σ)) : ℤ)) hN_pos hprod
  let S_ℓ : Finset (New.FinPlace F) := (New.finite_natCast_mem (K := F) ℓ).toFinset
  have hfin_of_unrℓ : ∀ (χ : Gal(New.Ω/F) →* O'ˣ), IsAdicContinuousChar χ →
      (∀ v : New.FinPlace F, (ℓ : 𝓞 F) ∉ v.asIdeal → v ∉ S_tame →
        ∀ A : New.ClosurePlace, New.IsPlaceOver A v →
          ∀ g ∈ New.inertiaGroup Gal(New.Ω/F) A, χ g = 1) →
      (∀ v : New.FinPlace F, (ℓ : 𝓞 F) ∈ v.asIdeal →
        ∀ g ∈ New.inertiaGroup Gal(New.Ω/F) (New.placeOver v), χ g = 1) →
      ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ g : Gal(New.Ω/F), χ g ^ N₀ = 1 := by
    intro χ hχ hunr_out hunr_in
    refine exists_pow_eq_one_of_open_local_ker hχ (S_ℓ ∪ S_tame)
      (fun v hv A hA g hg ↦ hunr_out v (fun hℓ ↦ hv (Finset.mem_union_left _ (by simpa [S_ℓ] using hℓ)))
        (fun ht ↦ hv (Finset.mem_union_right _ ht)) A hA g hg)
      (fun v hv ↦ ?_)
    by_cases hvℓ : (ℓ : 𝓞 F) ∈ v.asIdeal
    · let V_u : Subgroup (New.LocField v)ˣ :=
        (Units.map (Valued.v : Valuation (New.LocField v) (WithZero (Multiplicative ℤ))).toMonoidHom).ker
      have hVu_open : V_u.IsOpen := by
        rw [show V_u.IsOpen ↔ IsOpen (V_u : Set (New.LocField v)ˣ) from Iff.rfl, isOpen_iff_mem_nhds]
        intro x hx
        have hx1 : Valued.v x.1 = 1 := by simpa [V_u, Units.ext_iff] using hx
        exact Filter.mem_of_superset (Units.continuous_val.continuousAt.preimage_mem_nhds
          (Valued.locally_const (by rw [hx1]; exact one_ne_zero))) fun y hy ↦
            Units.ext (by simpa [V_u, hx1] using hy)
      refine ⟨V_u, hVu_open, fun x hx ↦ ?_⟩
      have hx1 : Valued.v x.1 = 1 := by simpa [V_u, Units.ext_iff] using hx
      obtain ⟨g, hg_ine, hg_art⟩ :=
        v.isPlaceOver_placeOver.exists_mem_inertiaGroup_localArtin_eq (Γ := Gal(New.Ω/F)) hx1
      exact ⟨hx1, by rw [v.isPlaceOver_placeOver.artinAt_eq_of_localArtin_eq hg_art, charLift_mk,
        hunr_in v hvℓ g hg_ine]⟩
    · exact exists_isOpen_tame_unit_ker hχ hvℓ
  let σ₀ : F →+* ℂ := (Classical.arbitrary (InfinitePlace F)).embedding
  by_cases h0 : wExp (New.placeOfEmb (ιp.toRingHom.comp σ₀)) = 0
  · obtain ⟨N₀, hN₀, hfin⟩ := hfin_of_unrℓ χ₁ hχ₁_cont
      (fun v hvℓ hvt A hA g hg ↦ (hunr_χ v hvℓ hvt A hA g hg).1)
      (fun v hvℓ ↦ by
        obtain ⟨σ, hσ⟩ := exists_complexEmb_placeOfEmb_eq ιp hvℓ
        have hw0 : wExp v = 0 := by
          have := hconst σ σ₀; rw [hσ, h0] at this; exact_mod_cast this
        by_contra hne
        have : wExp v = k - 1 := by simp [wExp, hne]
        omega)
    exact false_of_finite_order_char hk ι hf hf0 a ha htrace hdet hSiegel htr_χ hdet_χ hN₀ hfin
  · obtain ⟨N₀, hN₀, hfin⟩ := hfin_of_unrℓ χ₂ hχ₂_cont
      (fun v hvℓ hvt A hA g hg ↦ (hunr_χ v hvℓ hvt A hA g hg).2)
      (fun v hvℓ ↦ by
        obtain ⟨σ, hσ⟩ := exists_complexEmb_placeOfEmb_eq ιp hvℓ
        have hw_ne : wExp v ≠ 0 := by
          intro hzv; apply h0
          have := hconst σ σ₀; rw [hσ, hzv] at this; exact_mod_cast this.symm
        have hne1 : ¬ ∀ g ∈ New.inertiaGroup Gal(New.Ω/F) (New.placeOver v), χ₁ g = 1 := fun h1 ↦
          hw_ne (by dsimp only [wExp]; split_ifs; rfl)
        exact (h_dich v hvℓ).resolve_left hne1)
    exact false_of_finite_order_char hk ι hf hf0 a ha htrace hdet hSiegel
      (fun g ↦ (htr_χ g).trans (add_comm _ _)) (fun g ↦ (hdet_χ g).trans (mul_comm _ _)) hN₀ hfin

end Lib.BrumerStark.Galois
