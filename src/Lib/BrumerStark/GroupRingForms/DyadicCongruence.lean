module

public import Lib.BrumerStark.GroupRingForms.Conductor
public import Lib.BrumerStark.GroupRingForms.DyadicRingProps
public import Lib.BrumerStark.GroupRingForms.OddHeckeHom
public import Lib.BrumerStark.GroupRingForms.OrdProjWk
public import Lib.BrumerStark.GroupRingForms.OrdinaryAlgebra
public import Lib.BrumerStark.GroupRingForms.QExpPrinciple
public import Lib.BrumerStark.Interface.HilbertModularFormInterface
import Lib.HilbertModularForms.Eisenstein.WkHecke
import Mathlib.Order.Interval.Finset.Box
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Dyadic Pure-Case-2 congruence datum (BS2 Thm 5.3, `BS2_selfcontained_lead.md L439–446`)

Constructs the `2`-ordinary cusp form `F_k`, the reduced local Hecke algebra `𝕋 = 𝐓_𝔪` (via
`idempotentAtMaximal` / `idempotentFactor`), and the Eisenstein homomorphism `φ : 𝕋 ↠ R / (x)`
to prove `dyadicCongruence_of_silliman : SillimanHMFProp → DyadicCongruenceProp`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Lib.Iwasawa
  TauCeti.ClassFieldTheory Lib.HilbertModularForms
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra nonZeroDivisors IsMulCommutative

namespace Lib.BrumerStark

section DyadicCongruence

variable {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]

/-- The `2`-ordinary cuspidal space `S_k(𝔫, R, ψ)^{2-ord}` at level `𝔫 = wkLevel 𝔠 D.T ∅ .one`
over `R = dyadicHiRingOver F H O₀ D.τ`. -/
def dyadicOrdCuspForms (D : DyadicData F H) (O₀ : Type) [CommRing O₀] [Algebra ℤ_[2] O₀]
    [Module.Finite ℤ_[2] O₀] (P : PolarizationData F) (𝔠 : (Ideal (𝓞 F))⁰)
    (hadm : IsAdmissibleModulus F H (narrowRayModulus 𝔠))
    (hS_dvd : ∀ 𝔭 ∈ D.S, 𝔭.asIdeal ∣ (wkLevel 𝔠 D.T ∅ .one).1) {k : ℤ} (hk : 1 ≤ k) :
    Submodule (dyadicHiRingOver F H O₀ D.τ) (QExpansion F (dyadicHiRingOver F H O₀ D.τ)) :=
  let R := dyadicHiRingOver F H O₀ D.τ
  letI : Module.Finite ℤ_[2] R := moduleFinite_dyadicHiRingOver_padicInt (F := F) (H := H) O₀ D.τ
  letI : IsNoetherianRing R := isNoetherianRing_of_finite_padicInt (p := 2) R
  letI : IsAdicComplete (Ideal.span {(2 : R)}) R := isAdicComplete_span_prime_of_finite (p := 2) R
  letI : Finite (R ⧸ Ideal.span {(2 : R)}) := finite_quot_span_prime_of_finite (p := 2) R
  ordCuspFormsOverChar P (Ideal.span {(2 : R)}) hk (wkLevel 𝔠 D.T ∅ .one)
    (wkChar 𝔠 D.T ∅ .one (canonicalHMFChar hadm R)) D.S hS_dvd

omit [NumberField.IsTotallyReal F] in
private theorem heckeQ_coeffModEq {R : Type} [CommRing R] (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (ψ : NarrowRayClassGroup 𝔫 →* Rˣ) (𝔮 : (Ideal (𝓞 F))⁰) (J : Ideal R)
    {c₁ c₂ : QExpansion F R} (h : QExpansion.CoeffModEq J c₁ c₂) :
    QExpansion.CoeffModEq J (heckeQ k 𝔫 ψ 𝔮 c₁) (heckeQ k 𝔫 ψ 𝔮 c₂) := by
  classical
  intro 𝔪
  simp only [heckeQ, LinearMap.coe_mk, AddHom.coe_mk, QExpansion.coeff]
  rw [add_sub_add_comm]; refine J.add_mem (h (𝔪 * 𝔮)) ?_
  split_ifs
  · rw [← mul_sub]; exact J.mul_mem_left _ (h (idealDiv 𝔪 𝔮))
  · simp

private theorem padicInt_isUnit_of_coprime {p n : ℕ} [Fact p.Prime] (hcop : Nat.Coprime n p) :
    IsUnit (n : ℤ_[p]) := by
  rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_natCast,
    ZMod.natCast_eq_zero_iff]
  exact fun h ↦ (Fact.out : p.Prime).not_dvd_one (hcop.symm.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl h)

/-- **BS2 Thm 5.2 + ordinary projection**: projects the cusp form from `(b₂)` onto
`dyadicOrdCuspForms` and proves its `T_𝔮` (`𝔮 ∉ S ∪ T`), `U_𝔭` (`𝔭 ∈ S`), and `c(1)` congruences
modulo `x`.

Proof sketch: apply `ordProjCuspForms` to `Ftilde` at `Sord = D.S` and `I = Ideal.span {(2 : R)}`.
By `ordProjCuspForms_coeffModEq_of_heckeQProd_modEq` and `heckeQProd_pow_wkCoeff_one_modEq`,
`QExpansion.CoeffModEq (Ideal.span {x}) Fk (coeffQExp (wkCoeff 1 𝔠 D.T ∅ ψ₀ .one))`.
1. Good `T_𝔮` (`𝔮 ∉ D.S`, `𝔮 ∉ D.T`): since `𝔮 ∉ D.S`, `(2 : 𝓞 F) ∉ 𝔮.asIdeal` (by `D.hS_all`),
   so `Ideal.absNorm 𝔮.asIdeal` is odd (`coprime_absNorm_of_notMem_prime`), hence a unit in `ℤ_[2]`.
   By `hk_cong`, `(Ideal.absNorm 𝔮.asIdeal : R) ^ (k - 1) - 1 ∈ Ideal.span {x}`, so `heckeQ k`
   agrees with `heckeQ 1` mod `x`, and `heckeQ_wkCoeff_good` + `charOnIdeal_canonicalHMFChar` give
   eigenvalue `1 + diamondChar F H R 𝔮`.
2. Bad `U_𝔭` (`𝔭 ∈ D.S`): `𝔭.asIdeal ∣ 𝔠.1` (by `h𝔠`) and `𝔭 ∉ D.T` (by `D.hST`), so
   `heckeQ_wkCoeff_U_one` gives eigenvalue `1`.
3. `c(1, Fk) - 1 ∈ Ideal.span {x}` by `wkCoeff_one`. -/
theorem exists_dyadic_ordinary_cuspForm (D : DyadicData F H) (O₀ : Type) [CommRing O₀]
    [IsDomain O₀] [IsDiscreteValuationRing O₀] [Algebra ℤ_[2] O₀] [Module.Finite ℤ_[2] O₀]
    (P : PolarizationData F) (𝔠 : (Ideal (𝓞 F))⁰)
    (hadm : IsAdmissibleModulus F H (narrowRayModulus 𝔠))
    (h𝔠 : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔠.1 ↔ v ∈ D.S)
    (hS_dvd : ∀ 𝔭 ∈ D.S, 𝔭.asIdeal ∣ (wkLevel 𝔠 D.T ∅ .one).1)
    {x : dyadicHiRingOver F H O₀ D.τ} {k : ℕ} (hk3 : 3 ≤ k)
    (hk_cong : ∀ u : ℤ_[2]ˣ,
      algebraMap ℤ_[2] (dyadicHiRingOver F H O₀ D.τ) ((u : ℤ_[2]) ^ (k - 1) - 1) ∈ Ideal.span {x})
    {Ftilde : QExpansion F (dyadicHiRingOver F H O₀ D.τ)}
    (hFtilde_mem : Ftilde ∈ cuspFormsOverChar P k (wkLevel 𝔠 D.T ∅ .one)
      (dyadicHiRingOver F H O₀ D.τ)
      (wkChar 𝔠 D.T ∅ .one (canonicalHMFChar hadm (dyadicHiRingOver F H O₀ D.τ))))
    (hFtilde_cong : QExpansion.CoeffModEq (Ideal.span {x}) Ftilde
      (coeffQExp (wkCoeff 1 𝔠 D.T ∅
        (canonicalHMFChar hadm (dyadicHiRingOver F H O₀ D.τ)) .one))) :
    let R := dyadicHiRingOver F H O₀ D.τ
    let 𝔫 := wkLevel 𝔠 D.T ∅ .one
    let ψ := wkChar 𝔠 D.T ∅ .one (canonicalHMFChar hadm R)
    ∃ Fk ∈ dyadicOrdCuspForms D O₀ P 𝔠 hadm hS_dvd (k := (k : ℤ)) (by omega),
      (∀ v : HeightOneSpectrum (𝓞 F), v ∉ D.S → v ∉ D.T →
        QExpansion.CoeffModEq (Ideal.span {x})
          (heckeQ k 𝔫 ψ (primeIdeal0 v) Fk)
          ((1 + diamondChar F H R v) • Fk)) ∧
      (∀ v ∈ D.S,
        QExpansion.CoeffModEq (Ideal.span {x})
          (heckeQ k 𝔫 ψ (primeIdeal0 v) Fk) Fk) ∧
      Fk.coeff 1 - 1 ∈ Ideal.span {x} := by
  intro R 𝔫 ψ
  let ψ₀ := canonicalHMFChar hadm R
  have : Module.Finite ℤ_[2] R := moduleFinite_dyadicHiRingOver_padicInt (F := F) (H := H) O₀ D.τ
  have : IsNoetherianRing R := isNoetherianRing_of_finite_padicInt (p := 2) R
  have : IsAdicComplete (Ideal.span {(2 : R)}) R := isAdicComplete_span_prime_of_finite (p := 2) R
  have : Finite (R ⧸ Ideal.span {(2 : R)}) := finite_quot_span_prime_of_finite (p := 2) R
  let Fk_sub := ordProjCuspForms P (Ideal.span {(2 : R)}) (by omega : (1 : ℤ) ≤ k) 𝔫 ψ D.S hS_dvd
    ⟨Ftilde, hFtilde_mem⟩
  let Fk : QExpansion F R := Fk_sub.1
  let W₁ : QExpansion F R := coeffQExp (wkCoeff 1 𝔠 D.T ∅ ψ₀ .one)
  have hFk_cong : QExpansion.CoeffModEq (Ideal.span {x}) Fk W₁ := by
    refine ordProjCuspForms_coeffModEq_of_heckeQProd_modEq P (p := 2) (by omega) 𝔫 ψ D.S hS_dvd
      hFtilde_cong fun r 𝔪 ↦ ?_
    obtain ⟨N₀, hN₀⟩ := heckeQProd_pow_wkCoeff_one_modEq (p := 2) (k : ℤ) 𝔠 𝔫 D.T D.S ψ₀ ψ hS_dvd
      (fun 𝔭 h𝔭 ↦ Finset.disjoint_left.mp D.hST h𝔭) r 𝔪
    exact ⟨N₀, fun N hN ↦ Ideal.mem_sup_left (hN₀ N hN)⟩
  refine ⟨Fk, ⟨Fk_sub, ⟨⟨Ftilde, hFtilde_mem⟩, rfl⟩, rfl⟩, fun v hvS hvT ↦ ?_, fun v hvS ↦ ?_, ?_⟩
  · have hstep1 := heckeQ_coeffModEq (k : ℤ) 𝔫 ψ (primeIdeal0 v) (Ideal.span {x}) hFk_cong
    have hstep2 : QExpansion.CoeffModEq (Ideal.span {x})
        (heckeQ (k : ℤ) 𝔫 ψ (primeIdeal0 v) W₁) ((1 + diamondChar F H R v) • W₁) := by
      have hu := padicInt_isUnit_of_coprime
        (coprime_absNorm_of_notMem_prime (p := 2) (fun h ↦ hvS (D.hS_all v h)))
      have hnorm : (Ideal.absNorm v.asIdeal : R) ^ (k - 1) - 1 ∈ Ideal.span {x} := by
        simpa [map_sub, map_pow, map_one, map_natCast] using hk_cong hu.unit
      have hvc : ¬ v.asIdeal ∣ 𝔠.1 := (h𝔠 v).not.mpr hvS
      have hψ_eq : charOnIdeal ψ (primeIdeal0 v).1 = diamondChar F H R v := by
        simpa [primeIdeal0_val] using
          charOnIdeal_wkChar_eq_diamondChar hadm R D.T ∅ .one hvc hvT (Finset.notMem_empty v)
      have hψ₀_eq : charOnIdeal ψ₀ (primeIdeal0 v).1 = diamondChar F H R v := by
        simpa [primeIdeal0_val] using charOnIdeal_canonicalHMFChar hadm R hvc
      have hgood := fun 𝔪 ↦ heckeQ_wkCoeff_good (k := 1) 𝔠 𝔫 D.T ∅ ψ₀ ψ
        (by decide : WkVariant.one ≠ .dual) v.isPrime
        (fun w hw h ↦ hvT (HeightOneSpectrum.ext (h.trans (primeIdeal0_val v)) ▸ hw)) (by simp)
        (hψ_eq.trans hψ₀_eq.symm) (c := W₁) rfl 𝔪
      intro 𝔪
      have hdiff : (heckeQ (k : ℤ) 𝔫 ψ (primeIdeal0 v) W₁).coeff 𝔪 -
          (heckeQ (1 : ℤ) 𝔫 ψ (primeIdeal0 v) W₁).coeff 𝔪 ∈ Ideal.span {x} := by
        classical
        simp only [heckeQ, LinearMap.coe_mk, AddHom.coe_mk, QExpansion.coeff]; rw [add_sub_add_comm, sub_self, zero_add]
        split_ifs
        · rw [show ((k : ℤ) - 1).toNat = k - 1 by omega, show ((1 : ℤ) - 1).toNat = 0 by rfl,
            pow_zero, mul_one, primeIdeal0_val,
            show charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : R) ^ (k - 1) *
                W₁.1 (idealDiv 𝔪 (primeIdeal0 v)) -
              charOnIdeal ψ v.asIdeal * W₁.1 (idealDiv 𝔪 (primeIdeal0 v)) =
              charOnIdeal ψ v.asIdeal * W₁.1 (idealDiv 𝔪 (primeIdeal0 v)) *
                ((Ideal.absNorm v.asIdeal : R) ^ (k - 1) - 1) by ring]
          exact Ideal.mul_mem_left _ _ hnorm
        · simp
      rw [show ((1 + diamondChar F H R v) • W₁).coeff 𝔪 =
          (heckeQ (1 : ℤ) 𝔫 ψ (primeIdeal0 v) W₁).coeff 𝔪 from by
        rw [hgood 𝔪, hψ₀_eq]; simp [QExpansion.coeff, add_comm]]
      exact hdiff
    have hstep3 : QExpansion.CoeffModEq (Ideal.span {x})
        ((1 + diamondChar F H R v) • W₁) ((1 + diamondChar F H R v) • Fk) := fun 𝔪 ↦ by
      simp only [QExpansion.coeff, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, ← mul_sub]
      exact Ideal.mul_mem_left _ _ (coeffModEq_symm hFk_cong 𝔪)
    exact coeffModEq_trans hstep1 (coeffModEq_trans hstep2 hstep3)
  · have hstep1 := heckeQ_coeffModEq (k : ℤ) 𝔫 ψ (primeIdeal0 v) (Ideal.span {x}) hFk_cong
    have hstep2 : heckeQ (k : ℤ) 𝔫 ψ (primeIdeal0 v) W₁ = W₁ := by
      have hchar : charOnIdeal ψ v.asIdeal = 0 := charOnIdeal_eq_zero_of_dvd ψ (hS_dvd v hvS) dvd_rfl
      have hU := heckeQ_wkCoeff_U_one (k := 1) 𝔠 𝔫 D.T ∅ ψ₀ ψ ((h𝔠 v).mpr hvS)
        (hS_dvd v hvS) (Finset.disjoint_left.mp D.hST hvS) (c := W₁) rfl
      ext 𝔪
      · have h_eq : (heckeQ (k : ℤ) 𝔫 ψ (primeIdeal0 v) W₁).coeff 𝔪 =
            (heckeQ (1 : ℤ) 𝔫 ψ (primeIdeal0 v) W₁).coeff 𝔪 := by
          classical
          simp only [heckeQ, LinearMap.coe_mk, AddHom.coe_mk, QExpansion.coeff,
            primeIdeal0_val, hchar, zero_mul, ite_self, add_zero]
        change (heckeQ (k : ℤ) 𝔫 ψ (primeIdeal0 v) W₁).coeff 𝔪 = W₁.coeff 𝔪
        simpa [h_eq] using hU 𝔪
      · simp [heckeQ, QExpansion.const, primeIdeal0_val, hchar, W₁, coeffQExp]
    rw [hstep2] at hstep1; exact coeffModEq_trans hstep1 (coeffModEq_symm hFk_cong)
  · simpa [W₁, coeffQExp, QExpansion.coeff, wkCoeff_one] using hFk_cong 1

private theorem dyadicCongruenceDatum_of_heckeAlg (D : DyadicData F H)
    (Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H)) (O₀ : Type) [CommRing O₀] [IsDomain O₀]
    [IsDiscreteValuationRing O₀] [Algebra ℤ_[2] O₀] (hfinO : Module.Finite ℤ_[2] O₀)
    {x : dyadicHiRingOver F H O₀ D.τ}
    (hx_eq : (2 : dyadicHiRingOver F H O₀ D.τ) ^ Module.finrank ℚ F * x =
      algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (dyadicHiRingOver F H O₀ D.τ) Θ_sharp)
    (hx_nzd : x ∈ (dyadicHiRingOver F H O₀ D.τ)⁰) (hx_nu : ¬ IsUnit x)
    {k : ℕ} (hk_odd : Odd k) (hk3 : 3 ≤ k)
    (hk_cong : ∀ u : ℤ_[2]ˣ, algebraMap ℤ_[2] (dyadicHiRingOver F H O₀ D.τ) ((u : ℤ_[2]) ^ (k - 1) - 1) ∈ Ideal.span {x})
    {Tglob : Type} [CommRing Tglob] [Algebra O₀ Tglob] [Algebra (dyadicHiRingOver F H O₀ D.τ) Tglob]
    [IsScalarTower O₀ (dyadicHiRingOver F H O₀ D.τ) Tglob] [Algebra ℤ_[2] Tglob]
    (hfin2 : Module.Finite ℤ_[2] Tglob) (hfinR : Module.Finite (dyadicHiRingOver F H O₀ D.τ) Tglob)
    (hRed : IsReduced Tglob) (hTF : Module.IsTorsionFree O₀ Tglob)
    (genOp : HeightOneSpectrum (𝓞 F) → Tglob)
    (hadjoin_glob : Algebra.adjoin (dyadicHiRingOver F H O₀ D.τ) (genOp '' ({w | w ∉ D.S ∧ w ∉ D.T} ∪ (D.S : Set _))) = ⊤)
    (φ_glob : Tglob →ₐ[dyadicHiRingOver F H O₀ D.τ] dyadicHiRingOver F H O₀ D.τ ⧸ Ideal.span {x})
    (hφ_surj : Function.Surjective φ_glob)
    (hφ_T : ∀ v ∉ D.S, v ∉ D.T → φ_glob (genOp v) =
      Ideal.Quotient.mk (Ideal.span {x}) (1 + diamondChar F H (dyadicHiRingOver F H O₀ D.τ) v))
    (hφ_U : ∀ v ∈ D.S, φ_glob (genOp v) = 1) : Nonempty (DyadicCongruenceDatum F H D Θ_sharp) := by
  let R := dyadicHiRingOver F H O₀ D.τ; let J : Ideal R := Ideal.span {x}
  have : Nontrivial R := ⟨⟨x, 1, fun h ↦ hx_nu (h ▸ isUnit_one)⟩⟩
  have : IsLocalRing R := isLocalRing_dyadicHiRingOver D O₀
  have : Nontrivial (R ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr fun h ↦ hx_nu (Ideal.span_singleton_eq_top.mp h)
  have : IsLocalRing (R ⧸ J) := isLocalRing_quotient_of_isLocalRing J
  let 𝔐 : Ideal Tglob := Ideal.comap φ_glob.toRingHom (IsLocalRing.maximalIdeal (R ⧸ J))
  have h𝔐 : 𝔐.IsMaximal := Ideal.comap_isMaximal_of_surjective φ_glob.toRingHom hφ_surj
  let e : Tglob := idempotentAtMaximal 2 𝔐 h𝔐
  obtain ⟨he_idem, he_not_mem, _⟩ := idempotentAtMaximal_spec (p := 2) 𝔐 h𝔐
  let Hecke := idempotentFactor e; let π : Tglob →ₐ[R] Hecke := Ideal.Quotient.mkₐ R (Ideal.span {1 - e})
  have hφ_e : φ_glob e = 1 := map_idempotent_eq_one_of_isLocalRing φ_glob.toRingHom he_idem
    fun h0 ↦ he_not_mem (show φ_glob.toRingHom e ∈ IsLocalRing.maximalIdeal (R ⧸ J) by
      rw [h0]; exact Ideal.zero_mem _)
  let φ : Hecke →ₐ[R] R ⧸ J := Ideal.Quotient.liftₐ (Ideal.span {1 - e}) φ_glob fun a ha ↦ by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha; change φ_glob.toRingHom ((1 - e) * b) = 0
    rw [φ_glob.toRingHom.map_mul, φ_glob.toRingHom.map_sub, φ_glob.toRingHom.map_one,
      show φ_glob.toRingHom e = 1 from hφ_e, sub_self, zero_mul]
  have himg : (fun v ↦ π (genOp v)) '' ({v | v ∉ D.S ∧ v ∉ D.T} ∪ (D.S : Set _)) =
      π '' (genOp '' ({v | v ∉ D.S ∧ v ∉ D.T} ∪ (D.S : Set _))) := by ext y; simp [Set.mem_image]
  have hadjoin : Algebra.adjoin R ((fun v ↦ π (genOp v)) '' {v | v ∉ D.S ∧ v ∉ D.T} ∪
      (fun v ↦ π (genOp v)) '' (D.S : Set (HeightOneSpectrum (𝓞 F)))) = ⊤ := by
    rw [← Set.image_union, himg, ← AlgHom.map_adjoin, hadjoin_glob]
    exact eq_top_iff.mpr fun h _ ↦ let ⟨t, ht⟩ := Ideal.Quotient.mk_surjective h; ⟨t, trivial, ht⟩
  exact ⟨{
    O₀ := O₀, finiteO := hfinO, x := x, two_pow_mul_x := hx_eq, x_mem_nonZeroDivisors := hx_nzd,
    x_not_isUnit := hx_nu, k := k, k_odd := hk_odd, three_le_k := hk3, k_cong := hk_cong,
    Hecke := Hecke, instIsScalarTower := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun a ↦ by
      change Ideal.Quotient.mk _ (algebraMap O₀ Tglob a) = Ideal.Quotient.mk _ (algebraMap R Tglob (algebraMap O₀ R a))
      rw [IsScalarTower.algebraMap_apply O₀ R Tglob]),
    isLocalRing := (isLocalRing_and_complete_idempotentFactor (p := 2) 𝔐 h𝔐).choose,
    isReduced := (isReduced_and_torsionFree_idempotentFactor (O := O₀) he_idem).1 hRed,
    finite := Module.Finite.of_surjective π.toLinearMap Ideal.Quotient.mk_surjective,
    torsionFree := (isReduced_and_torsionFree_idempotentFactor (O := O₀) he_idem).2 hTF,
    T := fun v ↦ π (genOp v), U := fun v ↦ π (genOp v), adjoin_eq_top := hadjoin, φ := φ,
    φ_surjective := fun y ↦ let ⟨t, ht⟩ := hφ_surj y; ⟨π t, ht⟩, φ_T := hφ_T, φ_U := hφ_U }⟩

/-- Assembly of `DyadicCongruenceDatum` in the non-unit case `¬ IsUnit x₀` (BS2 Thm 5.3).

Proof sketch:
1. Choose `P : PolarizationData F` (`Classical.arbitrary _`) and `𝔠` via
   `exists_admissible_modulus_exact D.S D.hS_ram` (`v.asIdeal ∣ 𝔠.1 ↔ v ∈ D.S`).
2. Apply `(b₂)` (`DyadicEisCuspCongruenceProp`) to obtain `O₀`; set
   `x := dyadicHiRingBaseChange O₀ D.τ x₀ ∈ R := dyadicHiRingOver F H O₀ D.τ`. By
   `dyadicHiRingBaseChange_algebraMap` and `dyadicHiRingBaseChange_nzd_and_not_isUnit`,
   `2^g * x = Θ_sharp`, `x ∈ R⁰`, and `¬ IsUnit x` (so `Nontrivial R` and `IsLocalRing R` by
   `isLocalRing_dyadicHiRingOver`).
3. Obtain `k`, `hk_odd`, `hk3`, `hk_cong`, `Ftilde` from `(b₂)`, then `Fk ∈ M := dyadicOrdCuspForms`
   from `exists_dyadic_ordinary_cuspForm`.
4. Let `𝐓_glob := heckeAlgebraOn k 𝔫 ψ ({w | w ∉ D.S ∧ w ∉ D.T} ∪ D.S) M hM` (`CommRing` via
   `commRing_heckeAlgebraOn`, `IsReduced` via `(d)` dyadic + `heckeQProd_bijOn_ordCuspFormsOverChar`,
   `Module.Finite R` via `moduleFinite_heckeAlgebraOn`, `Module.IsTorsionFree O₀` via
   `isTorsionFree_heckeAlgebraOn` + `isTorsionFree_dyadicHiRingOver_O`).
5. Let `I_ann := heckeCoeffAnnIdeal ... (Ideal.span {x}) ⟨Fk, hFk⟩`. By `hT_cong` and `hU_cong`,
   `algebraMap R (𝐓_glob ⧸ I_ann)` is surjective, and by `Fk.coeff 1 - 1 ∈ Ideal.span {x}` its
   kernel is `Ideal.span {x}`, yielding `R ⧸ Ideal.span {x} ≃ₐ[R] 𝐓_glob ⧸ I_ann` and hence a
   surjective `φ_glob : 𝐓_glob →ₐ[R] R ⧸ Ideal.span {x}` with `φ_glob (T v) = mk (1 + ψ(v))` and
   `φ_glob (U v) = 1`.
6. Since `R ⧸ Ideal.span {x}` is a nontrivial local ring (`isLocalRing_quotient_of_isLocalRing`),
   let `𝔐` be the pullback of its maximal ideal along `φ_glob`, `e := idempotentAtMaximal 2 𝔐 h𝔐`,
   and `Hecke := idempotentFactor e`. Then `Hecke` is local, reduced, finite over `R`,
   `O₀`-torsion-free, generated by the images of `T_𝔮` and `U_𝔭`, and `φ_glob` descends to
   `φ : Hecke →ₐ[R] R ⧸ Ideal.span {x}` via `map_idempotent_eq_one_of_isLocalRing`. -/
theorem nonempty_dyadicCongruenceDatum_of_not_isUnit {C : BaseFieldClass} (hC : C.pred F)
    (D : DyadicData F H)
    (Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H)) (hΘ : IsStickelbergerSharpT F H D.S D.T Θ_sharp)
    {x₀ : dyadicHiRing F H D.τ}
    (hx₀_eq : (2 : dyadicHiRing F H D.τ) ^ Module.finrank ℚ F * x₀ =
      algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (dyadicHiRing F H D.τ) Θ_sharp)
    (hx₀_nzd : x₀ ∈ (dyadicHiRing F H D.τ)⁰) (hx₀_nu : ¬ IsUnit x₀)
    (hSill : SillimanHMFFor C) :
    Nonempty (DyadicCongruenceDatum F H D Θ_sharp) := by
  classical
  obtain ⟨P⟩ := (inferInstance : Nonempty (PolarizationData F))
  obtain ⟨𝔠, hadm, h𝔠⟩ := exists_admissible_modulus_exact (F := F) (H := H) D.S D.hS_ram
  have hS_dvd : ∀ 𝔭 ∈ D.S, 𝔭.asIdeal ∣ (wkLevel 𝔠 D.T ∅ .one).1 := fun 𝔭 h𝔭 ↦
    dvd_mul_of_dvd_left ((h𝔠 𝔭).mpr h𝔭) _
  obtain ⟨O₀, instCRO, instDO, instDVRO, instAlgO, hfinO, hb2⟩ :=
    hSill.2.2.2.1 F H hC D Θ_sharp hΘ P 𝔠 hadm (fun v hv ↦ (h𝔠 v).mp hv)
  let R := dyadicHiRingOver F H O₀ D.τ
  let x : R := dyadicHiRingBaseChange (F := F) (H := H) O₀ D.τ x₀
  have hx_eq : (2 : R) ^ Module.finrank ℚ F * x =
      algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) R Θ_sharp := by
    rw [← dyadicHiRingBaseChange_algebraMap (F := F) (H := H) O₀ D.τ Θ_sharp, ← hx₀_eq,
      map_mul, map_pow, map_ofNat]
  obtain ⟨hx_nzd, hx_nu⟩ := dyadicHiRingBaseChange_nzd_and_not_isUnit D O₀ hx₀_nzd hx₀_nu
  obtain ⟨k, hk_odd, hk3, hk_cong, Ftilde, hFtilde_mem, hFtilde_cong⟩ := hb2 x hx_eq
  obtain ⟨Fk, hFk, hT_cong, hU_cong, hFk_one⟩ :=
    exists_dyadic_ordinary_cuspForm D O₀ P 𝔠 hadm h𝔠 hS_dvd hk3 hk_cong hFtilde_mem hFtilde_cong
  let 𝔫 := wkLevel 𝔠 D.T ∅ .one
  let ψ := wkChar 𝔠 D.T ∅ .one (canonicalHMFChar hadm R)
  have : Module.Finite ℤ_[2] R := moduleFinite_dyadicHiRingOver_padicInt (F := F) (H := H) O₀ D.τ
  have : IsNoetherianRing R := isNoetherianRing_of_finite_padicInt (p := 2) R
  have : IsAdicComplete (Ideal.span {(2 : R)}) R := isAdicComplete_span_prime_of_finite (p := 2) R
  have : Finite (R ⧸ Ideal.span {(2 : R)}) := finite_quot_span_prime_of_finite (p := 2) R
  let M := dyadicOrdCuspForms D O₀ P 𝔠 hadm hS_dvd (k := (k : ℤ)) (by omega)
  have hM_le : M ≤ cuspFormsOverChar P (k : ℤ) 𝔫 R ψ := Submodule.map_subtype_le _ _
  have : Module.Finite R M := Module.Finite.of_injective (Submodule.inclusion hM_le) (Submodule.inclusion_injective _)
  let S_all : Set (HeightOneSpectrum (𝓞 F)) := {w | w ∉ D.S ∧ w ∉ D.T} ∪ (D.S : Set _)
  have hM : ∀ v ∈ S_all, ∀ c ∈ M, heckeQ (k : ℤ) 𝔫 ψ (primeIdeal0 v) c ∈ M := fun v _ _ hc ↦
    heckeQ_mem_ordCuspFormsOverChar P (Ideal.span {(2 : R)}) (by omega) 𝔫 ψ D.S hS_dvd
      (hSill.1 F hC P (k : ℤ) (by omega) 𝔫).2 (complex_separates_dyadicHiRingOver D O₀) v hc
  let Tglob := heckeAlgebraOn (k : ℤ) 𝔫 ψ S_all M hM
  let : CommRing Tglob := commRing_heckeAlgebraOn (k : ℤ) 𝔫 ψ S_all M hM
  have hRed_glob : IsReduced Tglob := hSill.2.2.2.2.2.2 F H hC D O₀ P 𝔠 hadm (fun v hv ↦ (h𝔠 v).mp hv)
    ∅ (Finset.empty_subset _) .one (k : ℤ) (by omega) M hM_le hM
    (heckeQProd_bijOn_ordCuspFormsOverChar P (Ideal.span {(2 : R)}) (by omega) 𝔫 ψ D.S hS_dvd)
  have hFin_R : Module.Finite R Tglob := moduleFinite_heckeAlgebraOn (k : ℤ) 𝔫 ψ S_all M hM
  let : Algebra O₀ Tglob := ((algebraMap R Tglob).comp (algebraMap O₀ R)).toAlgebra
  let : IsScalarTower O₀ R Tglob := IsScalarTower.of_algebraMap_eq' rfl
  have : Module.IsTorsionFree O₀ R := isTorsionFree_dyadicHiRingOver_O D O₀
  have hTF_glob : Module.IsTorsionFree O₀ Tglob := by
    have htf := isTorsionFree_heckeAlgebraOn (O := O₀) (R := R) (k : ℤ) 𝔫 ψ S_all M hM
    rw [Module.isTorsionFree_iff_smul_eq_zero] at htf ⊢
    exact fun c t hct ↦ htf c t (by change (algebraMap O₀ R c) • t = 0; rwa [Algebra.smul_def])
  let : Algebra ℤ_[2] Tglob := ((algebraMap R Tglob).comp (algebraMap ℤ_[2] R)).toAlgebra
  have hFin_2 : Module.Finite ℤ_[2] Tglob :=
    let : IsScalarTower ℤ_[2] R Tglob := IsScalarTower.of_algebraMap_eq' rfl; Module.Finite.trans R Tglob
  let genOp (v : HeightOneSpectrum (𝓞 F)) : Tglob :=
    if hv : v ∈ S_all then ⟨(heckeQ (k : ℤ) 𝔫 ψ (primeIdeal0 v)).restrict (hM v hv),
      Algebra.subset_adjoin ⟨⟨v, hv⟩, rfl⟩⟩ else 0
  have hgenOp : ∀ v (hv : v ∈ S_all), ((genOp v).1 ⟨Fk, hFk⟩).1 = heckeQ (k : ℤ) 𝔫 ψ (primeIdeal0 v) Fk :=
    fun v hv ↦ by dsimp only [genOp]; simp only [hv, ↓reduceDIte]; rfl
  let J : Ideal R := Ideal.span {x}; let I_ann : Ideal Tglob := heckeCoeffAnnIdeal (k : ℤ) 𝔫 ψ S_all M hM J ⟨Fk, hFk⟩
  let W := Tglob ⧸ I_ann; let mk_ann : Tglob →ₐ[R] W := Ideal.Quotient.mkₐ R I_ann
  have hmk_T : ∀ v, v ∉ D.S → v ∉ D.T → mk_ann (genOp v) = algebraMap R W (1 + diamondChar F H R v) :=
    fun v hvS hvT ↦ by
      rw [← sub_eq_zero, ← AlgHom.commutes mk_ann, ← map_sub]
      change Ideal.Quotient.mk I_ann (genOp v - algebraMap R Tglob (1 + diamondChar F H R v)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]; intro 𝔪
      change (((genOp v).1 ⟨Fk, hFk⟩).1.coeff 𝔪 - ((1 + diamondChar F H R v) • Fk).coeff 𝔪) - 0 ∈ J
      rw [sub_zero, hgenOp v (Or.inl ⟨hvS, hvT⟩)]; exact hT_cong v hvS hvT 𝔪
  have hmk_U : ∀ v ∈ D.S, mk_ann (genOp v) = 1 := fun v hvS ↦ by
    rw [← sub_eq_zero, ← map_one mk_ann, ← map_sub]
    change Ideal.Quotient.mk I_ann (genOp v - 1) = 0; rw [Ideal.Quotient.eq_zero_iff_mem]; intro 𝔪
    change (((genOp v).1 ⟨Fk, hFk⟩).1.coeff 𝔪 - Fk.coeff 𝔪) - 0 ∈ J
    rw [sub_zero, hgenOp v (Or.inr hvS)]; exact hU_cong v hvS 𝔪
  have hsurj_RW : Function.Surjective (Algebra.ofId R W) := fun w ↦ by
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective w
    suffices h : ∀ (f : Module.End R M) (hf : f ∈ Tglob), ∃ r : R, algebraMap R W r = mk_ann ⟨f, hf⟩ from h t.1 t.2
    intro f hf; induction hf using Algebra.adjoin_induction with
    | mem _ hy =>
      rcases hy with ⟨⟨v, hv⟩, rfl⟩
      rw [show (⟨(heckeQ (k : ℤ) 𝔫 ψ (primeIdeal0 v)).restrict (hM v hv),
          Algebra.subset_adjoin ⟨⟨v, hv⟩, rfl⟩⟩ : Tglob) = genOp v from by dsimp only [genOp]; simp only [hv, ↓reduceDIte]]
      rcases hv with ⟨hvS, hvT⟩ | hvS
      · exact ⟨1 + diamondChar F H R v, (hmk_T v hvS hvT).symm⟩
      · exact ⟨1, (map_one (algebraMap R W)).trans (hmk_U v hvS).symm⟩
    | algebraMap r => exact ⟨r, (AlgHom.commutes mk_ann r).symm⟩
    | add x₁ y₁ hx₁ hy₁ ih₁ ih₂ =>
      obtain ⟨r₁, hr₁⟩ := ih₁; obtain ⟨r₂, hr₂⟩ := ih₂
      exact ⟨r₁ + r₂, by rw [(algebraMap R W).map_add, hr₁, hr₂]; exact (mk_ann.map_add ⟨x₁, hx₁⟩ ⟨y₁, hy₁⟩).symm⟩
    | mul x₁ y₁ hx₁ hy₁ ih₁ ih₂ =>
      obtain ⟨r₁, hr₁⟩ := ih₁; obtain ⟨r₂, hr₂⟩ := ih₂
      exact ⟨r₁ * r₂, by rw [(algebraMap R W).map_mul, hr₁, hr₂]; exact (mk_ann.map_mul ⟨x₁, hx₁⟩ ⟨y₁, hy₁⟩).symm⟩
  have hker_RW : RingHom.ker (Algebra.ofId R W).toRingHom = J := by
    ext r; change Ideal.Quotient.mk I_ann (algebraMap R Tglob r) = 0 ↔ r ∈ J; rw [Ideal.Quotient.eq_zero_iff_mem]
    refine ⟨fun hr ↦ ?_, fun hr 𝔪 ↦ ?_⟩
    · have hr1 : r * Fk.coeff 1 - 0 ∈ J := hr 1; rw [sub_zero] at hr1
      simpa [mul_sub, mul_one] using J.sub_mem hr1 (J.mul_mem_left r hFk_one)
    · change r * Fk.coeff 𝔪 - 0 ∈ J; rw [sub_zero]; exact J.mul_mem_right (Fk.coeff 𝔪) hr
  let eW : (R ⧸ J) ≃ₐ[R] W := (Ideal.quotientEquivAlgOfEq R hker_RW.symm).trans (Ideal.quotientKerAlgEquivOfSurjective hsurj_RW)
  have hadjoin_glob : Algebra.adjoin R (genOp '' S_all) = (⊤ : Subalgebra R Tglob) := by
    rw [eq_top_iff]; intro t _
    suffices h : ∀ (f : Module.End R M) (hf : f ∈ Tglob), (⟨f, hf⟩ : Tglob) ∈ Algebra.adjoin R (genOp '' S_all) from h t.1 t.2
    intro f hf; induction hf using Algebra.adjoin_induction with
    | mem _ hy => rcases hy with ⟨⟨v, hv⟩, rfl⟩; exact Algebra.subset_adjoin ⟨v, hv, by dsimp only [genOp]; simp only [hv, ↓reduceDIte]⟩
    | algebraMap r => exact Subalgebra.algebraMap_mem _ r
    | add _ _ _ _ ih₁ ih₂ => exact Subalgebra.add_mem _ ih₁ ih₂
    | mul _ _ _ _ ih₁ ih₂ => exact Subalgebra.mul_mem _ ih₁ ih₂
  exact dyadicCongruenceDatum_of_heckeAlg D Θ_sharp O₀ hfinO hx_eq hx_nzd hx_nu hk_odd hk3
    hk_cong hFin_2 hFin_R hRed_glob hTF_glob genOp hadjoin_glob (eW.symm.toAlgHom.comp mk_ann)
    (eW.symm.surjective.comp Ideal.Quotient.mk_surjective)
    (fun v hvS hvT ↦ by change eW.symm (mk_ann (genOp v)) = _; rw [hmk_T v hvS hvT, AlgEquiv.commutes eW.symm]; rfl)
    (fun v hvS ↦ by change eW.symm (mk_ann (genOp v)) = 1; rw [hmk_U v hvS, map_one])

/-- **BS2 Theorem 5.3 (`T-GRF` dyadic output)** restricted to an extension-closed base-field class
`C`: `SillimanHMFFor C` implies `DyadicCongruenceFor C`. -/
theorem dyadicCongruenceFor_of_silliman (C : BaseFieldClass) :
    SillimanHMFFor C → DyadicCongruenceFor C := by
  intro hSill F H _ _ _ _ _ _ _ _ hC D Θ_sharp hΘ
  obtain ⟨x₀, hx₀_eq, hx₀_nzd⟩ := hSill.2.2.2.2.1 F H hC D Θ_sharp hΘ
  by_cases hunit : IsUnit x₀
  · exact Or.inl ⟨x₀, hx₀_eq, hunit⟩
  · exact Or.inr
      (nonempty_dyadicCongruenceDatum_of_not_isUnit hC D Θ_sharp hΘ hx₀_eq hx₀_nzd hunit hSill)

/-- **BS2 Theorem 5.3 (`T-GRF` dyadic output)**: Contract `#7` (`SillimanHMFProp`) implies
Contract `#4₂` (`DyadicCongruenceProp`). -/
theorem dyadicCongruence_of_silliman : SillimanHMFProp → DyadicCongruenceProp :=
  fun hSill ↦ dyadicCongruenceFor_all_iff.mp
    (dyadicCongruenceFor_of_silliman .all (sillimanHMFFor_all_iff.mpr hSill))

end DyadicCongruence

end Lib.BrumerStark
