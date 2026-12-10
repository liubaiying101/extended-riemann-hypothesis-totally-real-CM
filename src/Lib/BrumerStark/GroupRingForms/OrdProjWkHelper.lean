module

public import Lib.BrumerStark.Interface.HilbertModularFormInterface
import Lib.BrumerStark.GroupRingForms.PadicComplexEmb
import Lib.HilbertModularForms.Eisenstein.WkHecke
import Lib.HilbertModularForms.Hecke.Commutative
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.Tactic.TypeStar

/-!
# Hecke Operator Lemmas for the Ordinary Projector on `wkCoeff`

Supporting lemmas for `OrdProjWk`: weight independence and `CoeffModEq`-stability of `U_𝔭` for
`𝔭 ∣ 𝔫`, commutation with `heckeQProd`, unit and finiteness lemmas, and the single-prime
stabilization `U_𝔭 ^ N! W_1 ≡ W_1 (mod p ^ r)` (`heckeQ_pow_wkCoeff_one_modEq`).
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms
open scoped NumberField nonZeroDivisors

namespace Lib.BrumerStark

section OrdProjWkHelper

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
/-- For `𝔭 ∣ 𝔫`, the operator `heckeQ k 𝔫 ψ 𝔭 = U_𝔭` does not depend on the weight `k`. -/
theorem heckeQ_eq_of_dvd {A : Type*} [CommRing A] (k₁ k₂ : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (ψ : NarrowRayClassGroup 𝔫 →* Aˣ) {𝔭 : HeightOneSpectrum (𝓞 F)} (h𝔭 : 𝔭.asIdeal ∣ 𝔫.1) :
    heckeQ k₁ 𝔫 ψ (primeIdeal0 𝔭) = heckeQ k₂ 𝔫 ψ (primeIdeal0 𝔭) := by
  have h0 : charOnIdeal ψ 𝔭.asIdeal = 0 := charOnIdeal_eq_zero_of_dvd ψ h𝔭 dvd_rfl
  exact LinearMap.ext fun c ↦ by ext 𝔪 <;> simp [heckeQ, h0]

omit [NumberField.IsTotallyReal F] in
private theorem heckeQ_coeffModEq_of_dvd {A : Type*} [CommRing A] (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (ψ : NarrowRayClassGroup 𝔫 →* Aˣ) {J : Ideal A} {𝔭 : HeightOneSpectrum (𝓞 F)}
    (h𝔭 : 𝔭.asIdeal ∣ 𝔫.1) {c₁ c₂ : QExpansion F A} (h : QExpansion.CoeffModEq J c₁ c₂) :
    QExpansion.CoeffModEq J (heckeQ k 𝔫 ψ (primeIdeal0 𝔭) c₁)
      (heckeQ k 𝔫 ψ (primeIdeal0 𝔭) c₂) := fun 𝔪 ↦ by
  have h0 : charOnIdeal ψ 𝔭.asIdeal = 0 := charOnIdeal_eq_zero_of_dvd ψ h𝔭 dvd_rfl
  simpa [heckeQ, QExpansion.coeff, h0] using h (𝔪 * primeIdeal0 𝔭)

omit [NumberField.IsTotallyReal F] in
/-- Powers of `heckeQProd k 𝔫 ψ S` preserve `QExpansion.CoeffModEq J` when every `𝔭 ∈ S`
divides `𝔫`. -/
theorem heckeQProd_pow_coeffModEq {A : Type*} [CommRing A] (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (ψ : NarrowRayClassGroup 𝔫 →* Aˣ) {J : Ideal A} (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hS : ∀ 𝔭 ∈ S, 𝔭.asIdeal ∣ 𝔫.1) :
    ∀ (n : ℕ) {c₁ c₂ : QExpansion F A}, QExpansion.CoeffModEq J c₁ c₂ →
      QExpansion.CoeffModEq J ((heckeQProd k 𝔫 ψ S ^ n) c₁) ((heckeQProd k 𝔫 ψ S ^ n) c₂) := by
  have hstep : ∀ {c₁ c₂ : QExpansion F A}, QExpansion.CoeffModEq J c₁ c₂ →
      QExpansion.CoeffModEq J (heckeQProd k 𝔫 ψ S c₁) (heckeQProd k 𝔫 ψ S c₂) := by
    classical
    induction S using Finset.induction_on with
    | empty => intro c₁ c₂ h; simpa [heckeQProd_empty] using h
    | insert 𝔭 S h𝔭 ih =>
      intro c₁ c₂ h
      rw [heckeQProd_insert k 𝔫 ψ h𝔭, mul_apply_eq_comp, mul_apply_eq_comp]
      exact heckeQ_coeffModEq_of_dvd k 𝔫 ψ (hS 𝔭 (Finset.mem_insert_self 𝔭 S))
        (ih (fun 𝔮 h𝔮 ↦ hS 𝔮 (Finset.mem_insert_of_mem h𝔮)) h)
  intro n
  induction n with
  | zero => intro c₁ c₂ h; simpa using h
  | succ n ih =>
    intro c₁ c₂ h
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    exact hstep (ih h)

omit [NumberField.IsTotallyReal F] in
/-- `heckeQ k 𝔫 ψ 𝔭` commutes with `heckeQProd k 𝔫 ψ S`. -/
theorem heckeQ_comm_heckeQProd {A : Type*} [CommRing A] (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (ψ : NarrowRayClassGroup 𝔫 →* Aˣ) (𝔭 : HeightOneSpectrum (𝓞 F))
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Commute (heckeQ k 𝔫 ψ (primeIdeal0 𝔭)) (heckeQProd k 𝔫 ψ S) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [heckeQProd_empty]; exact Commute.one_right _
  | insert 𝔮 S h𝔮 ih =>
    rw [heckeQProd_insert k 𝔫 ψ h𝔮]
    exact (heckeQ_comm_end k 𝔫 ψ 𝔭.isPrime 𝔮.isPrime).mul_right ih

omit [NumberField.IsTotallyReal F] in
/-- `charOnIdeal ψ 𝔭` is a unit for primes `𝔭 ∤ 𝔠`. -/
theorem isUnit_charOnIdeal {A : Type*} [CommRing A] {𝔠 : (Ideal (𝓞 F))⁰}
    (ψ : NarrowRayClassGroup 𝔠 →* Aˣ) {𝔭 : HeightOneSpectrum (𝓞 F)} (h𝔭 : ¬ 𝔭.asIdeal ∣ 𝔠.1) :
    IsUnit (charOnIdeal ψ 𝔭.asIdeal) := by
  have hmem : 𝔭.asIdeal ∈ TauCeti.GlobalNumberFields.integralIdealsPrimeTo (narrowRayModulus 𝔠) := by
    rw [TauCeti.GlobalNumberFields.Modulus.mem_integralIdealsPrimeTo,
      TauCeti.GlobalNumberFields.Modulus.isCoprimeTo_iff]
    refine ⟨𝔭.ne_bot, fun v hv hvd ↦ h𝔭 ?_⟩
    have hvc : v.asIdeal ∣ 𝔠.1 :=
      (TauCeti.GlobalNumberFields.Modulus.mem_support_iff (narrowRayModulus 𝔠) v).mp hv
    have hveq : v = 𝔭 :=
      HeightOneSpectrum.ext (𝔭.isMaximal.eq_of_le v.isPrime.ne_top (Ideal.le_of_dvd hvd)).symm
    exact hveq ▸ hvc
  simp only [charOnIdeal, hmem, ↓reduceDIte]
  exact Units.isUnit _

/-- `A ⧸ (p ^ r)` is finite for `A` finite over `ℤ_[p]`. -/
theorem finite_quot_span_prime_pow {p : ℕ} [Fact p.Prime] (A : Type*) [CommRing A]
    [Algebra ℤ_[p] A] [Module.Finite ℤ_[p] A] (r : ℕ) :
    Finite (A ⧸ Ideal.span {(p : A) ^ r}) := by
  have : IsNoetherianRing A := isNoetherianRing_of_finite_padicInt (p := p) A
  have : Finite (A ⧸ Ideal.span {(p : A)}) := finite_quot_span_prime_of_finite (p := p) A
  have hfin := finite_quot_pow_smul_top (R := A) (M := A) (Ideal.span {(p : A)}) r
  have heq : (Ideal.span {(p : A)} ^ r • ⊤ : Submodule A A) = Ideal.span {(p : A) ^ r} := by
    rw [Ideal.span_singleton_pow]; simp [smul_eq_mul, Ideal.mul_top]
  exact heq ▸ hfin

omit [NumberField.IsTotallyReal F] in
/-- Single-prime step of `heckeQProd_pow_wkCoeff_one_modEq`: for `𝔭 ∣ 𝔫` with `𝔭 ∉ T`,
`U_𝔭 ^ N!` fixes `wkCoeff 1 𝔠 T ∅ ψ .one` modulo `p ^ r` for all sufficiently large `N`. -/
theorem heckeQ_pow_wkCoeff_one_modEq {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A]
    [Algebra ℤ_[p] A] [Module.Finite ℤ_[p] A] (k : ℤ) (𝔠 𝔫 : (Ideal (𝓞 F))⁰)
    (T : Finset (HeightOneSpectrum (𝓞 F)))
    (ψ : NarrowRayClassGroup 𝔠 →* Aˣ) (ψ' : NarrowRayClassGroup 𝔫 →* Aˣ)
    {𝔭 : HeightOneSpectrum (𝓞 F)} (h𝔭𝔫 : 𝔭.asIdeal ∣ 𝔫.1) (h𝔭T : 𝔭 ∉ T) (r : ℕ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      QExpansion.CoeffModEq (Ideal.span {(p : A) ^ r})
        (((heckeQ k 𝔫 ψ' (primeIdeal0 𝔭)) ^ N.factorial)
          (coeffQExp (wkCoeff 1 𝔠 T ∅ ψ .one)))
        (coeffQExp (wkCoeff 1 𝔠 T ∅ ψ .one)) := by
  classical
  let w₁ : QExpansion F A := coeffQExp (wkCoeff 1 𝔠 T ∅ ψ .one)
  let U : Module.End A (QExpansion F A) := heckeQ k 𝔫 ψ' (primeIdeal0 𝔭)
  have hU1 : U = heckeQ 1 𝔫 ψ' (primeIdeal0 𝔭) := heckeQ_eq_of_dvd k 1 𝔫 ψ' h𝔭𝔫
  have h0 : charOnIdeal ψ' 𝔭.asIdeal = 0 := charOnIdeal_eq_zero_of_dvd ψ' h𝔭𝔫 dvd_rfl
  by_cases h𝔭𝔠 : 𝔭.asIdeal ∣ 𝔠.1
  · refine ⟨0, fun N _ ↦ ?_⟩
    have hfix : ∀ n : ℕ, ∀ 𝔪, ((U ^ n) w₁).coeff 𝔪 = w₁.coeff 𝔪 := fun n ↦ by
      induction n with
      | zero => intro 𝔪; simp
      | succ n ih =>
        intro 𝔪
        rw [pow_succ', mul_apply_eq_comp]
        have hstep := heckeQ_wkCoeff_U_one 1 𝔠 𝔫 T ∅ ψ ψ' h𝔭𝔠 h𝔭𝔫 h𝔭T
          (c := (U ^ n) w₁) (funext ih) 𝔪
        simp only [sub_self, Int.toNat_zero, pow_zero, one_mul, ← hU1] at hstep
        simpa [w₁] using hstep.trans (ih 𝔪)
    intro 𝔪
    simp [U, w₁, hfix N.factorial 𝔪]
  · have hconst0 : ∀ c : QExpansion F A, c.const = 0 → (U c).const = 0 := fun c hc ↦ by
      ext cl
      have hcl : c.2 (cl * (NarrowClassGroup.mk0 (primeIdeal0 𝔭))⁻¹) = 0 := congrFun hc _
      simp [U, heckeQ, QExpansion.const, hcl, h0]
    let w₂ : QExpansion F A := coeffQExp (wkCoeffGen 1 𝔠 T ∅ {𝔭} ψ)
    have hw₁_const : w₁.const = 0 := rfl
    have hw₂_const : w₂.const = 0 := rfl
    have hUw₁ : U w₁ - w₁ = charOnIdeal ψ 𝔭.asIdeal • w₂ := by
      ext 𝔪
      · have hsn := heckeQ_sub_norm_wkCoeffGen 1 𝔠 𝔫 T ∅ ∅ ψ ψ' h𝔭T (by simp) (by simp) h𝔭𝔫
          (c := w₁) rfl 𝔪
        rw [← hU1] at hsn
        simpa [w₁, w₂, QExpansion.coeff, coeffQExp] using hsn
      · have hc := hconst0 w₁ hw₁_const
        change (U w₁).const 𝔪 - w₁.const 𝔪 = charOnIdeal ψ 𝔭.asIdeal * w₂.const 𝔪
        rw [hc, hw₁_const, hw₂_const]; simp
    have hUw₂ : U w₂ = charOnIdeal ψ 𝔭.asIdeal • w₂ := by
      ext 𝔪
      · have hup := heckeQ_wkCoeff_U_oneP 1 𝔠 𝔫 T {𝔭} ψ ψ' (Finset.mem_singleton_self 𝔭) h𝔭𝔫
          h𝔭T (c := w₂) rfl 𝔪
        rw [← hU1] at hup
        exact hup
      · have hc := hconst0 w₂ hw₂_const
        change (U w₂).const 𝔪 = charOnIdeal ψ 𝔭.asIdeal * w₂.const 𝔪
        rw [hc, hw₂_const]; simp
    let x := charOnIdeal ψ 𝔭.asIdeal
    have hU2 : U (U w₁) = (x + 1) • U w₁ - x • w₁ := by
      have h1 : U (U w₁) - U w₁ = x • U w₁ - x • w₁ := by
        calc U (U w₁) - U w₁ = U (U w₁ - w₁) := (map_sub U _ _).symm
          _ = U (x • w₂) := by rw [hUw₁]
          _ = x • U w₂ := map_smul U _ _
          _ = x • (x • w₂) := by rw [hUw₂]
          _ = x • (U w₁ - w₁) := by rw [← hUw₁]
          _ = x • U w₁ - x • w₁ := smul_sub _ _ _
      calc U (U w₁) = (U (U w₁) - U w₁) + U w₁ := (sub_add_cancel _ _).symm
        _ = (x • U w₁ - x • w₁) + U w₁ := by rw [h1]
        _ = (x + 1) • U w₁ - x • w₁ := by rw [add_smul, one_smul]; abel
    let M : Submodule A (QExpansion F A) := Submodule.span A ({w₁, U w₁} : Set (QExpansion F A))
    have hw₁M : w₁ ∈ M := Submodule.subset_span (by simp)
    have hUw₁M : U w₁ ∈ M := Submodule.subset_span (by simp)
    have hM : ∀ c ∈ M, U c ∈ M := fun c hc ↦ by
      induction hc using Submodule.span_induction with
      | mem z hz =>
        rcases hz with rfl | rfl
        · exact hUw₁M
        · rw [hU2]; exact M.sub_mem (M.smul_mem _ hUw₁M) (M.smul_mem _ hw₁M)
      | zero => simp
      | add _ _ _ _ ha hb => rw [map_add]; exact M.add_mem ha hb
      | smul a _ _ ha => rw [map_smul]; exact M.smul_mem a ha
    have hfinM : Module.Finite A M := Module.Finite.span_of_finite A (Set.toFinite _)
    have : IsNoetherianRing A := isNoetherianRing_of_finite_padicInt (p := p) A
    have : Finite (A ⧸ Ideal.span {(p : A)}) := finite_quot_span_prime_of_finite (p := p) A
    let I := Ideal.span {(p : A)}
    have hfinQ : Finite (M ⧸ (I ^ r • ⊤ : Submodule A M)) := finite_quot_pow_smul_top I r
    let u : Aˣ := (isUnit_charOnIdeal ψ h𝔭𝔠).unit
    have hu : (u : A) = x := rfl
    let V : Module.End A (QExpansion F A) := ((u⁻¹ : Aˣ) : A) • ((x + 1) • LinearMap.id - U)
    have hV : ∀ c ∈ M, V c ∈ M := fun c hc ↦
      M.smul_mem _ (M.sub_mem (M.smul_mem _ hc) (hM c hc))
    let UM : Module.End A M := LinearMap.restrict U hM
    let VM : Module.End A M := LinearMap.restrict V hV
    have hUV_w1 : U (V w₁) = w₁ := by
      simp only [V, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, map_smul,
        map_sub, hU2, ← hu]
      have hcalc : (u + 1 : A) • U w₁ - ((u + 1 : A) • U w₁ - (u : A) • w₁) = (u : A) • w₁ := by abel
      rw [hcalc, smul_smul, Units.inv_mul, one_smul]
    have hUV : UM * VM = 1 := by
      refine LinearMap.ext fun ⟨z, hz⟩ ↦ Subtype.ext ?_
      induction hz using Submodule.span_induction with
      | mem y hy =>
        rcases hy with rfl | rfl
        · exact hUV_w1
        · change U (V (U w₁)) = U w₁
          have hcomm : U (V (U w₁)) = U (U (V w₁)) := by simp [V, map_smul, map_sub]
          rw [hcomm, hUV_w1]
      | zero => change U (V 0) = 0; simp
      | add y₁ y₂ hy₁ hy₂ ih₁ ih₂ =>
        change U (V (y₁ + y₂)) = y₁ + y₂
        simp only [map_add]; exact congrArg₂ (· + ·) ih₁ ih₂
      | smul a y hy ih =>
        change U (V (a • y)) = a • y
        simp only [map_smul]; exact congrArg (a • ·) ih
    have hVU : VM * UM = 1 := by
      refine LinearMap.ext fun ⟨z, hz⟩ ↦ Subtype.ext ?_
      change V (U z) = z
      have hcomm : V (U z) = U (V z) := by simp [V, map_smul, map_sub]
      rw [hcomm]
      exact congrArg Subtype.val (LinearMap.congr_fun hUV ⟨z, hz⟩)
    let Q := M ⧸ (I ^ r • ⊤ : Submodule A M)
    have hmod_mul : ∀ F G : Module.End A M, modPowEnd I (F * G) r = modPowEnd I F r * modPowEnd I G r :=
      fun _ _ ↦ by ext _; rfl
    have hmod_one : modPowEnd I (1 : Module.End A M) r = 1 := by ext _; rfl
    let uQ : (Module.End A Q)ˣ :=
      ⟨modPowEnd I UM r, modPowEnd I VM r,
        by rw [← hmod_mul, hUV, hmod_one], by rw [← hmod_mul, hVU, hmod_one]⟩
    have : Finite (Module.End A Q) := finite_moduleEnd
    have : Finite (Module.End A Q)ˣ := Finite.of_injective Units.val Units.val_injective
    refine ⟨orderOf uQ, fun N hN ↦ ?_⟩
    have huQpow : uQ ^ N.factorial = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_factorial (orderOf_pos uQ) hN)
    have hdiff : (UM ^ N.factorial) ⟨w₁, hw₁M⟩ - ⟨w₁, hw₁M⟩ ∈ (I ^ r • ⊤ : Submodule A M) := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
      have h1 := LinearMap.congr_fun (modPowEnd_pow_mkQ I UM r N.factorial) ⟨w₁, hw₁M⟩
      have hpowQ : modPowEnd I UM r ^ N.factorial = 1 := congrArg Units.val huQpow
      rw [hpowQ] at h1
      exact h1.symm
    have hpow_coe : ∀ n : ℕ, ((UM ^ n) ⟨w₁, hw₁M⟩).1 = (U ^ n) w₁ := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]; exact congrArg U ih
    intro 𝔪
    have hmem : ((UM ^ N.factorial) ⟨w₁, hw₁M⟩ - ⟨w₁, hw₁M⟩).1.coeff 𝔪 ∈ I ^ r :=
      Submodule.smul_induction_on hdiff
        (fun _ ha _ _ ↦ Ideal.mul_mem_right _ (I ^ r) ha) (fun _ _ hx hy ↦ Ideal.add_mem _ hx hy)
    rw [Submodule.coe_sub, hpow_coe, Ideal.span_singleton_pow] at hmem
    exact hmem

end OrdProjWkHelper

end Lib.BrumerStark
