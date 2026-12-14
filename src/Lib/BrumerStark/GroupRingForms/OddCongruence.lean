module

public import Lib.BrumerStark.GroupRingForms.Conductor
public import Lib.BrumerStark.GroupRingForms.OddCongruenceHelper
public import Lib.BrumerStark.GroupRingForms.OddRingProps
public import Lib.BrumerStark.GroupRingForms.OrdProjWk
public import Lib.BrumerStark.GroupRingForms.QExpPrinciple
public import Lib.HilbertModularForms.Hecke.Stabilization
import Lib.BrumerStark.Ribet.NonZeroDivisor
import Lib.HilbertModularForms.Eisenstein.WkHecke
import Lib.HilbertModularForms.FiniteDim.IntegralLatticeFG
import Mathlib.Order.Interval.Finset.Box
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Ordinary Odd-`ℓ` Group-Ring Cusp Form Congruences (DK Cors 8.19, 8.21, eqs. (108)–(109))

Constructs the `ℓ`-ordinary cuspidal group-ring form `F_k ∈ ordCuspFormsOverChar` at level
`𝔫 P' = wkLevel S.𝔠 S.D.T P' .oneP` from `EisCuspCongruenceCase1Prop` and
`EisCuspCongruenceCase2Prop`, and establishes:
* good `T_𝔩`-eigencongruence (108) mod `x Θ^#`,
* bad `U_𝔭`-eigencongruence (109) mod `x Θ^#` for `𝔭 ∈ S.Sram`,
* scalar detection `α • F_k ≡ 0 (mod x Θ^#) → α ∈ (x Θ^#)` (DK Thm 8.23), and
* `U`-detection `y • (∏_{𝔭 ∈ P'} (U_𝔭 - ψ(𝔭))) F_k ≡ 0 (mod x Θ^#) → y ∈ (Θ^#)` (DK Thm 8.23).
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Lib.Iwasawa
  Lib.HilbertModularForms
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra nonZeroDivisors IsMulCommutative

namespace Lib.BrumerStark

section OddCongruence

variable {ℓ : ℕ} [Fact ℓ.Prime] {F H : Type} [Field F] [NumberField F]
  [NumberField.IsTotallyReal F] [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]

/-- DK's `P'`: primes of `F` above `ℓ` not in `S.Sram`. -/
def oddPprime (S : OddHMFSetup ℓ F H) : Finset (HeightOneSpectrum (𝓞 F)) :=
  open Classical in primesDividing F ℓ \ S.Sram

theorem mem_oddPprime (S : OddHMFSetup ℓ F H) (v : HeightOneSpectrum (𝓞 F)) :
    v ∈ oddPprime S ↔ (ℓ : 𝓞 F) ∈ v.asIdeal ∧ v ∉ S.Sram := by
  classical
  simp [oddPprime, Finset.mem_sdiff, mem_primesDividing]

/-- Full level `𝔫 P' = wkLevel S.𝔠 S.D.T (oddPprime S) .oneP` for DK §8.4–8.5. -/
abbrev oddFullLevel (S : OddHMFSetup ℓ F H) : (Ideal (𝓞 F))⁰ :=
  wkLevel S.𝔠 S.D.T (oddPprime S) .oneP

/-- Full nebentypus character `ψ : G_{𝔫 P'}^+ →* S.Rˣ`. -/
abbrev oddFullChar (S : OddHMFSetup ℓ F H) : NarrowRayClassGroup (oddFullLevel S) →* S.Rˣ :=
  wkChar S.𝔠 S.D.T (oddPprime S) .oneP S.ψ

theorem primesDividing_dvd_oddFullLevel (S : OddHMFSetup ℓ F H)
    (h𝔠 : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ S.𝔠.1 ↔ v ∈ S.Sram) :
    ∀ 𝔭 ∈ primesDividing F ℓ, 𝔭.asIdeal ∣ (oddFullLevel S).1 := by
  intro 𝔭 h𝔭
  by_cases hv : 𝔭 ∈ S.Sram
  · have h1 : 𝔭.asIdeal ∣ S.𝔠.1 := (h𝔠 𝔭).mpr hv
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1 _) _
  · have hmem : 𝔭 ∈ oddPprime S := (mem_oddPprime S 𝔭).mpr ⟨mem_primesDividing.mp h𝔭, hv⟩
    exact dvd_mul_of_dvd_right (prime_dvd_prodIdeal_iff.mpr hmem) _

/-- The `ℓ`-ordinary cuspidal space `S_k(𝔫 P', S.R, ψ)^{ℓ-ord}` with canonical `S.R`-completeness
instances. -/
def oddOrdCuspForms (S : OddHMFSetup ℓ F H)
    (h𝔠 : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ S.𝔠.1 ↔ v ∈ S.Sram)
    {k : ℤ} (hk : 1 ≤ k) : Submodule S.R (QExpansion F S.R) :=
  letI : Module.Finite ℤ_[ℓ] S.R := moduleFinite_oddR_padicInt S
  letI : IsNoetherianRing S.R := isNoetherianRing_of_finite_padicInt (p := ℓ) S.R
  letI : IsAdicComplete (Ideal.span {(ℓ : S.R)}) S.R :=
    isAdicComplete_span_prime_of_finite (p := ℓ) S.R
  letI : Finite (S.R ⧸ Ideal.span {(ℓ : S.R)}) := finite_quot_span_prime_of_finite (p := ℓ) S.R
  ordCuspFormsOverChar S.P (Ideal.span {(ℓ : S.R)}) hk (oddFullLevel S) (oddFullChar S)
    (primesDividing F ℓ) (primesDividing_dvd_oddFullLevel S h𝔠)

private lemma mem_oddOrdCuspForms_ordProj (S : OddHMFSetup ℓ F H)
    (h𝔠 : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ S.𝔠.1 ↔ v ∈ S.Sram)
    {k : ℤ} (hk : 1 ≤ k) [instN : IsNoetherianRing S.R]
    [instC : IsAdicComplete (Ideal.span {(ℓ : S.R)}) S.R]
    [instQ : Finite (S.R ⧸ Ideal.span {(ℓ : S.R)})]
    [instM : Module.Finite S.R (cuspFormsOverChar S.P k (oddFullLevel S) S.R (oddFullChar S))]
    (f : cuspFormsOverChar S.P k (oddFullLevel S) S.R (oddFullChar S)) :
    (ordProjCuspForms S.P (Ideal.span {(ℓ : S.R)}) hk (oddFullLevel S) (oddFullChar S)
      (primesDividing F ℓ) (primesDividing_dvd_oddFullLevel S h𝔠) f).1 ∈ oddOrdCuspForms S h𝔠 hk := by
  have hindep : ∀ (N₁ N₂ : IsNoetherianRing S.R) (C₁ C₂ : IsAdicComplete (Ideal.span {(ℓ : S.R)}) S.R)
      (Q₁ Q₂ : Finite (S.R ⧸ Ideal.span {(ℓ : S.R)}))
      (M₁ M₂ : Module.Finite S.R (cuspFormsOverChar S.P k (oddFullLevel S) S.R (oddFullChar S))),
      @ordProjCuspForms F _ _ _ S.P S.R _ N₁ _ C₁ Q₁ k hk (oddFullLevel S) (oddFullChar S)
        (primesDividing F ℓ) (primesDividing_dvd_oddFullLevel S h𝔠) M₁ =
      @ordProjCuspForms F _ _ _ S.P S.R _ N₂ _ C₂ Q₂ k hk (oddFullLevel S) (oddFullChar S)
        (primesDividing F ℓ) (primesDividing_dvd_oddFullLevel S h𝔠) M₂ := fun N₁ N₂ C₁ C₂ Q₁ Q₂ M₁ M₂ ↦ by
    obtain rfl := Subsingleton.elim N₁ N₂; obtain rfl := Subsingleton.elim C₁ C₂
    obtain rfl := Subsingleton.elim Q₁ Q₂; obtain rfl := Subsingleton.elim M₁ M₂; rfl
  let _ : Module.Finite ℤ_[ℓ] S.R := moduleFinite_oddR_padicInt S
  let N₂ := isNoetherianRing_of_finite_padicInt (p := ℓ) S.R
  let C₂ := isAdicComplete_span_prime_of_finite (p := ℓ) S.R
  let Q₂ := finite_quot_span_prime_of_finite (p := ℓ) S.R
  let _ := N₂; let _ := C₂; let _ := Q₂
  change ((@ordProjCuspForms F _ _ _ S.P S.R _ instN _ instC instQ k hk _ _ _ _ instM) f).1 ∈ _
  rw [hindep instN N₂ instC C₂ instQ Q₂ instM inferInstance]
  exact Submodule.mem_map.mpr ⟨_, LinearMap.mem_range_self _ f, rfl⟩
private theorem oddFullChar_eq_comp_wkChar (S : OddHMFSetup ℓ F H) :
    oddFullChar S = (wkChar S.𝔠 S.D.T ∅ .one S.ψ).comp
      (TauCeti.GlobalNumberFields.classMap
        (narrowRayModulus_dvd_mul (wkLevel S.𝔠 S.D.T ∅ .one) (prodIdeal (oddPprime S)))) := by
  dsimp [oddFullChar, wkChar]
  rw [MonoidHom.comp_assoc, TauCeti.GlobalNumberFields.classMap_comp_classMap]
  rfl

/-- **DK Cor 8.19** (Case 1, `S.Sram = ∅`): constructs an `ℓ`-ordinary cusp form `F_k` in
`oddOrdCuspForms S h𝔠` congruent to `x · W_1(ψ, 1) - W_k(ψ, 1_{P'})` modulo `x Θ^#`, satisfying
congruences (108)–(109), scalar detection, and `U`-detection. -/
theorem exists_odd_ordinary_cuspForm_case1 (S : OddHMFSetup ℓ F H)
    (h𝔠 : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ S.𝔠.1 ↔ v ∈ S.Sram)
    (hSram : S.Sram = ∅) {C : BaseFieldClass} (hC : C.pred F)
    (h1 : EisCuspCongruenceCase1For C) (m : ℕ) :
    ∃ (k : ℕ) (hk : 1 < k), (ℓ - 1) * ℓ ^ m ∣ k - 1 ∧
      ∃ x ∈ S.R⁰, ∃ Fk ∈ oddOrdCuspForms S h𝔠 (k := (k : ℤ)) (by omega),
        (∀ v : HeightOneSpectrum (𝓞 F), v ∉ S.D.T → (ℓ : 𝓞 F) ∉ v.asIdeal →
          QExpansion.CoeffModEq (Ideal.span {x * S.Θ})
            (heckeQ k (oddFullLevel S) (oddFullChar S) (primeIdeal0 v) Fk)
            (((Ideal.absNorm v.asIdeal : S.R) ^ (k - 1) + diamondChar F H S.R v) • Fk)) ∧
        (∀ v ∈ S.Sram,
          QExpansion.CoeffModEq (Ideal.span {x * S.Θ})
            (heckeQ k (oddFullLevel S) (oddFullChar S) (primeIdeal0 v) Fk) Fk) ∧
        (∀ α : S.R, QExpansion.CoeffModEq (Ideal.span {x * S.Θ}) (α • Fk) 0 →
          α ∈ Ideal.span {x * S.Θ}) ∧
        (∀ y : S.R, QExpansion.CoeffModEq (Ideal.span {x * S.Θ})
          (y • heckeQSubPsiProd k S.𝔠 (oddFullLevel S) S.ψ (oddFullChar S) (oddPprime S) Fk) 0 →
          y ∈ Ideal.span {S.Θ}) := by
  classical
  have : Module.Finite ℤ_[ℓ] S.O := S.finiteO
  have : Module.Finite ℤ_[ℓ] S.R := moduleFinite_oddR_padicInt S
  have : IsNoetherianRing S.R := isNoetherianRing_of_finite_padicInt (p := ℓ) S.R
  have : IsAdicComplete (Ideal.span {(ℓ : S.R)}) S.R := isAdicComplete_span_prime_of_finite (p := ℓ) S.R
  have : Finite (S.R ⧸ Ideal.span {(ℓ : S.R)}) := finite_quot_span_prime_of_finite (p := ℓ) S.R
  obtain ⟨m_Θ, hm_Θ⟩ := Ribet.exists_pow_ell_mem_span_theta S.hG'_coprime S.hG'_index S.χ _
  obtain ⟨M₁, N₁, hM₁, hN₁⟩ := h1 ℓ F H hC S hSram
  obtain ⟨k, hk, hdvd_m, hdvd_N1, hk_tot, hm_le_k⟩ := pick_odd_weight ℓ hM₁ N₁ m m_Θ
  obtain ⟨x, hx, Ftilde, hFtilde_mem, hFtilde_cong⟩ := hN₁ k hk hdvd_N1
  have hFtilde_lift : Ftilde ∈ cuspFormsOverChar S.P k (oddFullLevel S) S.R (oddFullChar S) :=
    oddFullChar_eq_comp_wkChar S ▸ cuspFormsOverChar_le_mul S.P k (wkLevel S.𝔠 S.D.T ∅ .one)
      (prodIdeal (oddPprime S)) S.R (wkChar S.𝔠 S.D.T ∅ .one S.ψ) hFtilde_mem
  have hP'eq : oddPprime S = primesDividing F ℓ := by simp [oddPprime, hSram]
  obtain ⟨z, hz_eq, hz_lim⟩ := heckeQProd_pow_wkCoeff_k_modEq (p := ℓ) (A := S.R) (k := (k : ℤ))
    (by omega) S.𝔠 (oddFullLevel S) S.D.T (oddPprime S) S.ψ (oddFullChar S)
    (fun 𝔭 h𝔭 ↦ ((mem_oddPprime S 𝔭).mp h𝔭).1) (fun 𝔭 _ ↦ mt (h𝔠 𝔭).mp (by simp [hSram]))
    (fun 𝔭 h𝔭 ↦ primesDividing_dvd_oddFullLevel S h𝔠 𝔭 (hP'eq ▸ h𝔭))
    (fun 𝔭 h𝔭 hvT ↦ S.D.hT_ℓ 𝔭 hvT (mem_primesDividing.mp (hP'eq ▸ h𝔭)))
  let W₁ : QExpansion F S.R := coeffQExp (wkCoeff 1 S.𝔠 S.D.T ∅ S.ψ .one)
  let WkP : QExpansion F S.R := coeffQExp (wkCoeff k S.𝔠 S.D.T (oddPprime S) S.ψ .oneP)
  let G : QExpansion F S.R := (ordProjCuspForms S.P (Ideal.span {(ℓ : S.R)}) (by omega)
    (oddFullLevel S) (oddFullChar S) (primesDividing F ℓ) (primesDividing_dvd_oddFullLevel S h𝔠)
    ⟨Ftilde, hFtilde_lift⟩).1
  have hG_mem : G ∈ oddOrdCuspForms S h𝔠 (k := (k : ℤ)) (by omega) :=
    mem_oddOrdCuspForms_ordProj S h𝔠 (by omega) ⟨Ftilde, hFtilde_lift⟩
  have hG_cong : QExpansion.CoeffModEq (Ideal.span {x * S.Θ}) G
      (coeffQExp fun 𝔪 ↦ x * W₁.coeff 𝔪 - (z : S.R) * WkP.coeff 𝔪) := by
    refine ordProjCuspForms_coeffModEq_of_heckeQProd_modEq S.P (p := ℓ) (A := S.R) (by omega)
      (oddFullLevel S) (oddFullChar S) (primesDividing F ℓ)
      (primesDividing_dvd_oddFullLevel S h𝔠) hFtilde_cong fun r 𝔪 ↦ ?_
    obtain ⟨N₁', hN₁'⟩ := heckeQProd_pow_wkCoeff_one_modEq (p := ℓ) (A := S.R) (k : ℤ)
      S.𝔠 (oddFullLevel S) S.D.T (primesDividing F ℓ) S.ψ (oddFullChar S)
      (primesDividing_dvd_oddFullLevel S h𝔠) (fun 𝔭 h𝔭 hvT ↦ S.D.hT_ℓ 𝔭 hvT (mem_primesDividing.mp h𝔭)) r 𝔪
    obtain ⟨N₂', hN₂'⟩ := hz_lim r 𝔪
    refine ⟨max N₁' N₂', fun N hN ↦ ?_⟩
    have hsplit : (coeffQExp fun 𝔪 ↦ x * wkCoeff 1 S.𝔠 S.D.T ∅ S.ψ .one 𝔪 -
        wkCoeff k S.𝔠 S.D.T ∅ S.ψ .one 𝔪 : QExpansion F S.R) =
        x • W₁ - coeffQExp (wkCoeff k S.𝔠 S.D.T ∅ S.ψ .one) := by ext <;> simp [coeffQExp, W₁]
    rw [hsplit, map_sub, map_smul]
    have hlin : (x • (heckeQProd (k : ℤ) (oddFullLevel S) (oddFullChar S)
          (primesDividing F ℓ) ^ N.factorial) W₁ - (heckeQProd (k : ℤ) (oddFullLevel S) (oddFullChar S)
            (primesDividing F ℓ) ^ N.factorial) (coeffQExp (wkCoeff k S.𝔠 S.D.T ∅ S.ψ .one))).coeff 𝔪 -
        (x * W₁.coeff 𝔪 - (z : S.R) * WkP.coeff 𝔪) =
        x * (((heckeQProd (k : ℤ) (oddFullLevel S) (oddFullChar S) (primesDividing F ℓ) ^ N.factorial) W₁).coeff 𝔪 -
          W₁.coeff 𝔪) - (((heckeQProd (k : ℤ) (oddFullLevel S) (oddFullChar S) (primesDividing F ℓ) ^ N.factorial)
            (coeffQExp (wkCoeff k S.𝔠 S.D.T ∅ S.ψ .one))).coeff 𝔪 - (z : S.R) * WkP.coeff 𝔪) := by
      simp only [QExpansion.coeff, Prod.fst_sub, Prod.smul_fst, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]; ring
    rw [hlin]
    have h2r : ((heckeQProd (k : ℤ) (oddFullLevel S) (oddFullChar S) (primesDividing F ℓ) ^ N.factorial)
        (coeffQExp (wkCoeff k S.𝔠 S.D.T ∅ S.ψ .one))).coeff 𝔪 - (z : S.R) * WkP.coeff 𝔪 ∈
        Ideal.span {(ℓ : S.R) ^ r} := by
      dsimp only [WkP, QExpansion.coeff, coeffQExp]
      rw [← hP'eq]
      exact hN₂' N (le_trans (le_max_right _ _) hN)
    exact Ideal.mem_sup_left ((Ideal.span {(ℓ : S.R) ^ r}).sub_mem
      ((Ideal.span {(ℓ : S.R) ^ r}).mul_mem_left x (hN₁' N (le_trans (le_max_left _ _) hN))) h2r)
  have hz_inv_sub : (↑(z⁻¹) : S.R) - 1 ∈ Ideal.span {S.Θ} :=
    units_inv_sub_one_mem_span_theta S (oddPprime S) (fun 𝔭 h𝔭 ↦ ((mem_oddPprime S 𝔭).mp h𝔭).1)
      (fun 𝔭 _ ↦ mt (h𝔠 𝔭).mp (by simp [hSram])) hm_Θ hm_le_k hz_eq
  let Fk : QExpansion F S.R := (↑(z⁻¹) : S.R) • G
  have hFk_cong : QExpansion.CoeffModEq (Ideal.span {x * S.Θ}) Fk (x • W₁ - WkP) := by
    intro 𝔪
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hz_inv_sub
    have hz_x : ((↑(z⁻¹) : S.R) * x - x) ∈ Ideal.span {x * S.Θ} := by
      rw [show (↑(z⁻¹) : S.R) * x - x = ((↑(z⁻¹) : S.R) - 1) * x by ring, hr,
        show S.Θ * r * x = r * (x * S.Θ) by ring]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
    have hzz : (↑(z⁻¹) : S.R) * (z : S.R) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have heq : Fk.coeff 𝔪 - (x • W₁ - WkP).coeff 𝔪 =
        (↑(z⁻¹) : S.R) * (G.coeff 𝔪 - (x * W₁.coeff 𝔪 - (z : S.R) * WkP.coeff 𝔪)) +
        ((↑(z⁻¹) : S.R) * x - x) * W₁.coeff 𝔪 := by
      calc Fk.coeff 𝔪 - (x • W₁ - WkP).coeff 𝔪
          = (↑(z⁻¹) : S.R) * G.coeff 𝔪 - (x * W₁.coeff 𝔪 - ((↑(z⁻¹) : S.R) * (z : S.R)) * WkP.coeff 𝔪) := by
            rw [hzz, one_mul]; rfl
        _ = _ := by ring
    rw [heq]
    exact (Ideal.span {x * S.Θ}).add_mem
      ((Ideal.span {x * S.Θ}).mul_mem_left (↑(z⁻¹) : S.R) (hG_cong 𝔪))
      ((Ideal.span {x * S.Θ}).mul_mem_right _ hz_x)
  refine ⟨k, hk, hdvd_m, x, hx, Fk, (oddOrdCuspForms S h𝔠 (k := (k : ℤ)) (by omega)).smul_mem _ hG_mem,
    ?_, fun v hv ↦ by simp [hSram] at hv, ?_, ?_⟩
  · intro v hvT hvℓ
    have hvc : ¬ v.asIdeal ∣ S.𝔠.1 := mt (h𝔠 v).mp fun hvS ↦ (S.hSram v).mp hvS (S.D.hram v hvℓ)
    have hvP' : v ∉ oddPprime S := fun h ↦ hvℓ ((mem_oddPprime S v).mp h).1
    have hψ_full : charOnIdeal (oddFullChar S) v.asIdeal = diamondChar F H S.R v :=
      charOnIdeal_wkChar_eq_diamondChar S.hadm S.R S.D.T (oddPprime S) .oneP hvc hvT hvP'
    have hψ_base : charOnIdeal S.ψ v.asIdeal = diamondChar F H S.R v :=
      charOnIdeal_canonicalHMFChar S.hadm S.R hvc
    have hWkP_eq : ∀ 𝔪, (heckeQ (k : ℤ) (oddFullLevel S) (oddFullChar S) (primeIdeal0 v) WkP).coeff 𝔪 =
        (((Ideal.absNorm v.asIdeal : S.R) ^ (k - 1) + diamondChar F H S.R v) • WkP).coeff 𝔪 := fun 𝔪 ↦ by
      have hk_nat : ((k : ℤ) - 1).toNat = k - 1 := by omega
      have hhg := heckeQ_wkCoeff_good (v := .oneP) (k : ℤ) S.𝔠 (oddFullLevel S) S.D.T (oddPprime S) S.ψ
        (oddFullChar S) (by decide) v.isPrime
        (fun w hw h ↦ hvT (HeightOneSpectrum.ext (h.trans (primeIdeal0_val v)) ▸ hw))
        (fun w hw h ↦ hvP' (HeightOneSpectrum.ext (h.trans (primeIdeal0_val v)) ▸ hw))
        (by rw [primeIdeal0_val]; exact hψ_full.trans hψ_base.symm) (c := WkP) rfl 𝔪
      rw [primeIdeal0_val, hk_nat, hψ_base, add_comm] at hhg
      exact hhg
    have hmid : QExpansion.CoeffModEq (Ideal.span {x * S.Θ})
        (heckeQ (k : ℤ) (oddFullLevel S) (oddFullChar S) (primeIdeal0 v) (x • W₁ - WkP))
        (((Ideal.absNorm v.asIdeal : S.R) ^ (k - 1) + diamondChar F H S.R v) • (x • W₁ - WkP)) := by
      intro 𝔪
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp
        (heckeQ_good_W1_modEq S h𝔠 (oddPprime S) hk.le hm_Θ hk_tot hvT hvℓ hvP' 𝔪)
      have hlin : (heckeQ (k : ℤ) (oddFullLevel S) (oddFullChar S) (primeIdeal0 v) (x • W₁ - WkP)).coeff 𝔪 -
          (((Ideal.absNorm v.asIdeal : S.R) ^ (k - 1) + diamondChar F H S.R v) • (x • W₁ - WkP)).coeff 𝔪 =
          x * ((heckeQ (k : ℤ) (oddFullLevel S) (oddFullChar S) (primeIdeal0 v) W₁).coeff 𝔪 -
            (((Ideal.absNorm v.asIdeal : S.R) ^ (k - 1) + diamondChar F H S.R v) • W₁).coeff 𝔪) := by
        simp only [map_sub, map_smul, QExpansion.coeff, Prod.fst_sub, Prod.smul_fst, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul] at *
        rw [hWkP_eq 𝔪]; ring
      rw [hlin, hr, show x * (S.Θ * r) = r * (x * S.Θ) by ring]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
    exact coeffModEq_trans
      (coeffModEq_heckeQ (k : ℤ) (oddFullLevel S) (oddFullChar S) (primeIdeal0 v) hFk_cong)
      (coeffModEq_trans hmid (coeffModEq_smul _ (coeffModEq_symm hFk_cong)))
  · intro α hα
    obtain ⟨𝔭, h𝔭⟩ := primesDividing_nonempty (F := F) ℓ
    exact mem_span_of_smul_wkCoeff_modEq_zero S (oddPprime S) k (hP'eq.symm ▸ h𝔭)
      (fun hvT ↦ S.D.hT_ℓ 𝔭 hvT (mem_primesDividing.mp h𝔭)) (mt (h𝔠 𝔭).mp (by simp [hSram]))
      (primesDividing_dvd_oddFullLevel S h𝔠 𝔭 h𝔭)
      (coeffModEq_trans (coeffModEq_smul α (coeffModEq_symm hFk_cong)) hα)
  · intro y hy
    have hP'_ne : (oddPprime S).Nonempty := hP'eq.symm ▸ primesDividing_nonempty ℓ
    have hyW := coeffModEq_trans
      (coeffModEq_smul y (coeffModEq_heckeQSubPsiProd (k : ℤ) S.𝔠 (oddFullLevel S) S.ψ
        (oddFullChar S) (oddPprime S) (coeffModEq_symm hFk_cong))) hy 1
    have hprod := heckeQSubPsiProd_wkCoeff (k : ℤ) S.𝔠 (oddFullLevel S) S.D.T (oddPprime S) S.ψ
      (oddFullChar S) (fun 𝔭 h𝔭 ↦ primesDividing_dvd_oddFullLevel S h𝔠 𝔭 (hP'eq ▸ h𝔭))
      (fun 𝔭 h𝔭 hvT ↦ S.D.hT_ℓ 𝔭 hvT (mem_primesDividing.mp (hP'eq ▸ h𝔭)))
    change y * (heckeQSubPsiProd (k : ℤ) S.𝔠 (oddFullLevel S) S.ψ (oddFullChar S) (oddPprime S)
      (x • W₁ - WkP)).coeff 1 - 0 ∈ Ideal.span {x * S.Θ} at hyW
    have hlin : (heckeQSubPsiProd (k : ℤ) S.𝔠 (oddFullLevel S) S.ψ (oddFullChar S) (oddPprime S)
        (x • W₁ - WkP)).coeff 1 =
        x * (heckeQSubPsiProd (k : ℤ) S.𝔠 (oddFullLevel S) S.ψ (oddFullChar S) (oddPprime S) W₁).coeff 1 -
        (heckeQSubPsiProd (k : ℤ) S.𝔠 (oddFullLevel S) S.ψ (oddFullChar S) (oddPprime S) WkP).coeff 1 := by
      simp [QExpansion.coeff]
    rw [hlin, hprod.1 1, hprod.2 hP'_ne 1, wkCoeff_one, mul_one, sub_zero, sub_zero] at hyW
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hyW
    have hy_eq : y = r * S.Θ := sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hx).2 _ (by
      have : y * x = x * S.Θ * r := hr; linear_combination this))
    rw [hy_eq]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton S.Θ))

/-- **DK Cor 8.21** (Case 2, `S.Sram.Nonempty`): constructs an `ℓ`-ordinary cusp form `F_k` in
`oddOrdCuspForms S h𝔠` congruent to `W_1(ψ, 1)` modulo `Θ^#` (with `x = 1`), satisfying congruences
(108)–(109), scalar detection, and `U`-detection. -/
theorem exists_odd_ordinary_cuspForm_case2 (S : OddHMFSetup ℓ F H)
    (h𝔠 : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ S.𝔠.1 ↔ v ∈ S.Sram)
    (hSram : S.Sram.Nonempty) {C : BaseFieldClass} (hC : C.pred F)
    (h2 : EisCuspCongruenceCase2For C) (m : ℕ) :
    ∃ (k : ℕ) (hk : 1 < k), (ℓ - 1) * ℓ ^ m ∣ k - 1 ∧
      ∃ x ∈ S.R⁰, ∃ Fk ∈ oddOrdCuspForms S h𝔠 (k := (k : ℤ)) (by omega),
        (∀ v : HeightOneSpectrum (𝓞 F), v ∉ S.D.T → (ℓ : 𝓞 F) ∉ v.asIdeal →
          QExpansion.CoeffModEq (Ideal.span {x * S.Θ})
            (heckeQ k (oddFullLevel S) (oddFullChar S) (primeIdeal0 v) Fk)
            (((Ideal.absNorm v.asIdeal : S.R) ^ (k - 1) + diamondChar F H S.R v) • Fk)) ∧
        (∀ v ∈ S.Sram,
          QExpansion.CoeffModEq (Ideal.span {x * S.Θ})
            (heckeQ k (oddFullLevel S) (oddFullChar S) (primeIdeal0 v) Fk) Fk) ∧
        (∀ α : S.R, QExpansion.CoeffModEq (Ideal.span {x * S.Θ}) (α • Fk) 0 →
          α ∈ Ideal.span {x * S.Θ}) ∧
        (∀ y : S.R, QExpansion.CoeffModEq (Ideal.span {x * S.Θ})
          (y • heckeQSubPsiProd k S.𝔠 (oddFullLevel S) S.ψ (oddFullChar S) (oddPprime S) Fk) 0 →
          y ∈ Ideal.span {S.Θ}) := by
  classical
  have : Module.Finite ℤ_[ℓ] S.O := S.finiteO
  have : Module.Finite ℤ_[ℓ] S.R := moduleFinite_oddR_padicInt S
  have : IsNoetherianRing S.R := isNoetherianRing_of_finite_padicInt (p := ℓ) S.R
  have : IsAdicComplete (Ideal.span {(ℓ : S.R)}) S.R := isAdicComplete_span_prime_of_finite (p := ℓ) S.R
  have : Finite (S.R ⧸ Ideal.span {(ℓ : S.R)}) := finite_quot_span_prime_of_finite (p := ℓ) S.R
  obtain ⟨m_Θ, hm_Θ⟩ := Ribet.exists_pow_ell_mem_span_theta S.hG'_coprime S.hG'_index S.χ _
  obtain ⟨M₂, N₂, hM₂, hN₂⟩ := h2 ℓ F H hC S hSram
  obtain ⟨k, hk, hdvd_m, hdvd_N2, hk_tot, _⟩ := pick_odd_weight ℓ hM₂ N₂ m m_Θ
  obtain ⟨Ftilde, hFtilde_mem, hFtilde_cong⟩ := hN₂ k hk hdvd_N2
  have hFtilde_lift : Ftilde ∈ cuspFormsOverChar S.P k (oddFullLevel S) S.R (oddFullChar S) :=
    oddFullChar_eq_comp_wkChar S ▸ cuspFormsOverChar_le_mul S.P k (wkLevel S.𝔠 S.D.T ∅ .one)
      (prodIdeal (oddPprime S)) S.R (wkChar S.𝔠 S.D.T ∅ .one S.ψ) hFtilde_mem
  let W₁ : QExpansion F S.R := coeffQExp (wkCoeff 1 S.𝔠 S.D.T ∅ S.ψ .one)
  let Fk : QExpansion F S.R := (ordProjCuspForms S.P (Ideal.span {(ℓ : S.R)}) (by omega)
    (oddFullLevel S) (oddFullChar S) (primesDividing F ℓ) (primesDividing_dvd_oddFullLevel S h𝔠)
    ⟨Ftilde, hFtilde_lift⟩).1
  have hFk_cong : QExpansion.CoeffModEq (Ideal.span {S.Θ}) Fk W₁ := by
    refine ordProjCuspForms_coeffModEq_of_heckeQProd_modEq S.P (p := ℓ) (A := S.R) (by omega)
      (oddFullLevel S) (oddFullChar S) (primesDividing F ℓ)
      (primesDividing_dvd_oddFullLevel S h𝔠) hFtilde_cong fun r 𝔪 ↦ ?_
    obtain ⟨N₀, hN₀⟩ := heckeQProd_pow_wkCoeff_one_modEq (p := ℓ) (A := S.R) (k : ℤ)
      S.𝔠 (oddFullLevel S) S.D.T (primesDividing F ℓ) S.ψ (oddFullChar S)
      (primesDividing_dvd_oddFullLevel S h𝔠) (fun 𝔭 h𝔭 hvT ↦ S.D.hT_ℓ 𝔭 hvT (mem_primesDividing.mp h𝔭)) r 𝔪
    exact ⟨N₀, fun N hN ↦ Ideal.mem_sup_left (hN₀ N hN)⟩
  refine ⟨k, hk, hdvd_m, 1, one_mem _, Fk,
    mem_oddOrdCuspForms_ordProj S h𝔠 (by omega) ⟨Ftilde, hFtilde_lift⟩, ?_, ?_, ?_, ?_⟩
  · intro v hvT hvℓ
    rw [one_mul]
    exact coeffModEq_trans
      (coeffModEq_heckeQ (k : ℤ) (oddFullLevel S) (oddFullChar S) (primeIdeal0 v) hFk_cong)
      (coeffModEq_trans (heckeQ_good_W1_modEq S h𝔠 (oddPprime S) hk.le hm_Θ hk_tot hvT hvℓ
          fun h ↦ hvℓ ((mem_oddPprime S v).mp h).1)
        (coeffModEq_smul _ (coeffModEq_symm hFk_cong)))
  · intro v hv
    rw [one_mul]
    have hvℓ : (ℓ : 𝓞 F) ∈ v.asIdeal := by
      by_contra hvℓ; exact (S.hSram v).mp hv (S.D.hram v hvℓ)
    have hvT : v ∉ S.D.T := fun hvT ↦ S.D.hT_ℓ v hvT hvℓ
    have hvdvd_full : v.asIdeal ∣ (oddFullLevel S).1 :=
      primesDividing_dvd_oddFullLevel S h𝔠 v (mem_primesDividing.mpr hvℓ)
    have hU : QExpansion.CoeffModEq (Ideal.span {S.Θ})
        (heckeQ (k : ℤ) (oddFullLevel S) (oddFullChar S) (primeIdeal0 v) W₁) W₁ := fun 𝔪 ↦ by
      have hchar : charOnIdeal (oddFullChar S) v.asIdeal = 0 :=
        charOnIdeal_eq_zero_of_dvd (oddFullChar S) hvdvd_full dvd_rfl
      have hU1 := heckeQ_wkCoeff_U_one 1 S.𝔠 (oddFullLevel S) S.D.T ∅ S.ψ (oddFullChar S)
        ((h𝔠 v).mpr hv) hvdvd_full hvT (c := W₁) rfl 𝔪
      have hUk : (heckeQ (k : ℤ) (oddFullLevel S) (oddFullChar S) (primeIdeal0 v) W₁).coeff 𝔪 =
          (heckeQ 1 (oddFullLevel S) (oddFullChar S) (primeIdeal0 v) W₁).coeff 𝔪 := by
        simp [heckeQ, QExpansion.coeff, primeIdeal0_val, hchar]
      simp [hUk, hU1]
    exact coeffModEq_trans
      (coeffModEq_heckeQ (k : ℤ) (oddFullLevel S) (oddFullChar S) (primeIdeal0 v) hFk_cong)
      (coeffModEq_trans hU (coeffModEq_symm hFk_cong))
  · intro α hα
    rw [one_mul] at hα ⊢
    simpa [W₁, QExpansion.coeff, coeffQExp, wkCoeff_one] using
      coeffModEq_trans (coeffModEq_smul α (coeffModEq_symm hFk_cong)) hα 1
  · intro y hy
    rw [one_mul] at hy
    have hyW := coeffModEq_trans (coeffModEq_smul y (coeffModEq_heckeQSubPsiProd (k : ℤ) S.𝔠
      (oddFullLevel S) S.ψ (oddFullChar S) (oddPprime S) (coeffModEq_symm hFk_cong))) hy 1
    have hprod := (heckeQSubPsiProd_wkCoeff (k : ℤ) S.𝔠 (oddFullLevel S) S.D.T (oddPprime S) S.ψ
      (oddFullChar S)
      (fun 𝔭 h𝔭 ↦ primesDividing_dvd_oddFullLevel S h𝔠 𝔭 (mem_primesDividing.mpr ((mem_oddPprime S 𝔭).mp h𝔭).1))
      (fun 𝔭 h𝔭 hvT ↦ S.D.hT_ℓ 𝔭 hvT ((mem_oddPprime S 𝔭).mp h𝔭).1)).1 1
    change y * (heckeQSubPsiProd (k : ℤ) S.𝔠 (oddFullLevel S) S.ψ (oddFullChar S) (oddPprime S) W₁).coeff 1 -
      0 ∈ Ideal.span {S.Θ} at hyW
    rwa [hprod, wkCoeff_one, mul_one, sub_zero] at hyW

/-- Unified odd-`ℓ` ordinary cusp form existence (Cases 1 and 2 combined). -/
theorem exists_odd_ordinary_cuspForm (S : OddHMFSetup ℓ F H)
    (h𝔠 : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ S.𝔠.1 ↔ v ∈ S.Sram)
    {C : BaseFieldClass} (hC : C.pred F)
    (h1 : EisCuspCongruenceCase1For C) (h2 : EisCuspCongruenceCase2For C) (m : ℕ) :
    ∃ (k : ℕ) (hk : 1 < k), (ℓ - 1) * ℓ ^ m ∣ k - 1 ∧
      ∃ x ∈ S.R⁰, ∃ Fk ∈ oddOrdCuspForms S h𝔠 (k := (k : ℤ)) (by omega),
        (∀ v : HeightOneSpectrum (𝓞 F), v ∉ S.D.T → (ℓ : 𝓞 F) ∉ v.asIdeal →
          QExpansion.CoeffModEq (Ideal.span {x * S.Θ})
            (heckeQ k (oddFullLevel S) (oddFullChar S) (primeIdeal0 v) Fk)
            (((Ideal.absNorm v.asIdeal : S.R) ^ (k - 1) + diamondChar F H S.R v) • Fk)) ∧
        (∀ v ∈ S.Sram,
          QExpansion.CoeffModEq (Ideal.span {x * S.Θ})
            (heckeQ k (oddFullLevel S) (oddFullChar S) (primeIdeal0 v) Fk) Fk) ∧
        (∀ α : S.R, QExpansion.CoeffModEq (Ideal.span {x * S.Θ}) (α • Fk) 0 →
          α ∈ Ideal.span {x * S.Θ}) ∧
        (∀ y : S.R, QExpansion.CoeffModEq (Ideal.span {x * S.Θ})
          (y • heckeQSubPsiProd k S.𝔠 (oddFullLevel S) S.ψ (oddFullChar S) (oddPprime S) Fk) 0 →
          y ∈ Ideal.span {S.Θ}) := by
  rcases S.Sram.eq_empty_or_nonempty with h | h
  · exact exists_odd_ordinary_cuspForm_case1 S h𝔠 h hC h1 m
  · exact exists_odd_ordinary_cuspForm_case2 S h𝔠 h hC h2 m

end OddCongruence

end Lib.BrumerStark
