module

public import Lib.HilbertModularForms.Geometry.Engine.RMTateLevelQSeries
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtBaseQ0
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtCuspQExp
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

/-!
# Cyclotomic Galois Character and Index Permutation (`ExtGalChar`)

For `σ : Gal(K_ext ep / ℚ)`:
1. `galCycloChar ep σ : ℕ`: `Coprime _ (m_ext ep)` with `σ_O (u : O_ext ep) = (u : O_ext ep) ^ galCycloChar ep σ`
   for every `(m_ext ep)`-th root of unity `u : (O_ext ep)ˣ`.
2. `galIndexPerm ep σ : Equiv.Perm (ExtIndex ep)` fixing `Sum.inl (Sum.inl 0)` and
   `Sum.inl (Sum.inr ())`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain NumberField Submodule TauCeti
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section CycloChar

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

lemma exists_galCycloChar (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ)) :
    ∃ k : ℕ, Nat.Coprime k (m_ext ep) ∧
      ∀ (d : ℕ), d ∣ m_ext ep → ∀ u : (O_ext ep)ˣ, u ^ d = 1 →
        ringOfIntegersAlgEquiv σ (u : O_ext ep) = (u : O_ext ep) ^ k := by
  have : NeZero ((m_ext ep : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr (m_ext_ne_zero ep)⟩
  have : IsCyclotomicExtension {m_ext ep} ℚ (K_ext ep) :=
    CyclotomicField.isCyclotomicExtension (m_ext ep) ℚ
  obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot ℚ (K_ext ep)
    (Set.mem_singleton (m_ext ep)) (m_ext_ne_zero ep)
  have hm0 : 0 < m_ext ep := Nat.pos_of_ne_zero (m_ext_ne_zero ep)
  have hm_ge8 : 8 ≤ m_ext ep := by
    have h1 : 0 < (NumberField.discr F).natAbs := Int.natAbs_pos.mpr (NumberField.discr_ne_zero F)
    have : Finite (RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1)) := ep.instFiniteAug
    have h2 : 0 < Nat.card (RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1)) := Nat.card_pos
    have h3 : 0 < extEvenPhaseOrder ep := Nat.pos_of_ne_zero (extEvenPhaseOrder_ne_zero ep)
    have h4 : 0 < ep.r' * ep.r' := mul_pos ep.hr'.pos ep.hr'.pos
    have hp : 1 ≤ (NumberField.discr F).natAbs *
        Nat.card (RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1)) *
        extEvenPhaseOrder ep * (ep.r' * ep.r') :=
      Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero h1.ne' h2.ne') h3.ne') h4.ne')
    dsimp [m_ext]; nlinarith
  have hσ_pow : (σ ζ) ^ m_ext ep = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
  obtain ⟨k, _, hk⟩ := hζ.eq_pow_of_pow_eq_one hσ_pow
  have hσsym_pow : (σ.symm ζ) ^ m_ext ep = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
  obtain ⟨k', _, hk'⟩ := hζ.eq_pow_of_pow_eq_one hσsym_pow
  have hk_ne : k ≠ 0 := fun hk0 ↦ by
    rw [hk0, pow_zero] at hk
    exact hζ.ne_one (by omega) (σ.injective (hk.symm.trans (map_one σ).symm))
  have hk'_ne : k' ≠ 0 := fun hk0 ↦ by
    rw [hk0, pow_zero] at hk'
    exact hζ.ne_one (by omega) (σ.symm.injective (hk'.symm.trans (map_one σ.symm).symm))
  have hkk' : ζ ^ (k * k') = ζ := by
    have h1 := congrArg σ hk'
    rw [map_pow, σ.apply_symm_apply, ← hk, ← pow_mul] at h1
    exact h1
  have hkk'_pos : 1 ≤ k * k' := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hk_ne hk'_ne)
  have hdvd_kk' : m_ext ep ∣ k * k' - 1 := by
    rw [← hζ.pow_eq_one_iff_dvd]
    apply mul_right_cancel₀ (hζ.ne_zero hm0.ne')
    rw [← pow_succ, Nat.sub_add_cancel hkk'_pos, hkk', one_mul]
  have hcop : Nat.Coprime k (m_ext ep) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd1 : Nat.gcd k (m_ext ep) ∣ k * k' := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
    have hd3 : Nat.gcd k (m_ext ep) ∣ k * k' - 1 := dvd_trans (Nat.gcd_dvd_right _ _) hdvd_kk'
    exact Nat.dvd_one.mp ((Nat.dvd_sub hd1 hd3).trans (by rw [Nat.sub_sub_self hkk'_pos]))
  refine ⟨k, hcop, fun d hd u hu ↦ ?_⟩
  obtain ⟨q, hq⟩ := hd
  have hud : (u : O_ext ep) ^ d = 1 := by
    simpa using congrArg (Units.val : (O_ext ep)ˣ → O_ext ep) hu
  have hu_pow : (u : O_ext ep) ^ m_ext ep = 1 :=
    (congrArg (fun n : ℕ ↦ (u : O_ext ep) ^ n) hq).trans (by rw [pow_mul, hud, one_pow])
  have huK : ((u : O_ext ep) : K_ext ep) ^ m_ext ep = 1 := by
    have h1 := congrArg (algebraMap (O_ext ep) (K_ext ep)) hu_pow
    simpa only [map_pow, map_one] using h1
  obtain ⟨a, _, ha⟩ := hζ.eq_pow_of_pow_eq_one huK
  refine Subtype.ext ?_
  change σ ((u : O_ext ep) : K_ext ep) = (((u : O_ext ep) ^ k : O_ext ep) : K_ext ep)
  rw [← ha, map_pow, ← hk, ← pow_mul, mul_comm k a, pow_mul, ha]
  push_cast; rfl

/-- Cyclotomic Galois character `k_σ : ℕ` for `σ : Gal(K_ext ep / ℚ)`. -/
def galCycloChar (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ)) : ℕ :=
  (exists_galCycloChar ep σ).choose

lemma galCycloChar_coprime (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ)) :
    Nat.Coprime (galCycloChar ep σ) (m_ext ep) :=
  (exists_galCycloChar ep σ).choose_spec.1

lemma galCycloChar_pow (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ)) {d : ℕ}
    (hd : d ∣ m_ext ep) {u : (O_ext ep)ˣ} (hu : u ^ d = 1) :
    ringOfIntegersAlgEquiv σ (u : O_ext ep) = (u : O_ext ep) ^ galCycloChar ep σ :=
  (exists_galCycloChar ep σ).choose_spec.2 d hd u hu

lemma zeta_aug_order_eq (ep : ExtParams P 𝔫 cl) :
    (ζ_aug_ext ep) ^ Nat.card (RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1)) = 1 :=
  pow_order_eq_one_of_iota (hιO_ext ep) (hζ_aug_ext ep) (pow_zetaLevelComplex_aug ep)

lemma zeta_ev_order_eq (ep : ExtParams P 𝔫 cl) :
    (ζ_ev_ext ep) ^ extEvenPhaseOrder ep = 1 :=
  pow_order_eq_one_of_iota (hιO_ext ep) (hζ_ev_ext ep) (pow_zetaEvenComplex ep)

lemma zeta_sep_order_eq (ep : ExtParams P 𝔫 cl) :
    (ζ_sep_ext ep) ^ extSepPhaseOrder ep = 1 :=
  pow_order_eq_one_of_iota (hιO_ext ep) (hζ_sep_ext ep) (pow_zetaSepComplex ep)

end CycloChar

section IndexPerm

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

lemma dualIndex1_nsmul_zero (ep : ExtParams P 𝔫 cl) {N : ℕ} (hN : N ≠ 0)
    (x : RMDualIndex1 (P.t cl) ep.e N) :
    (N * polDegree (P.t cl) ep.e : ℤ) • x = 0 := by
  induction x using Quotient.inductionOn' with | _ y =>
  have hNF : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have he0 : ep.e ≠ 0 := ne_zero_of_isTotallyPositive ep.he.2.1
  let yF : F := y.1
  have hy_dual : ((N : F) * ep.e) * yF ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have h : yF ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((N : F) * ep.e))⁻¹ *
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := y.2
    rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at h
    obtain ⟨z, hz, hyz⟩ := h
    rwa [hyz, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hNF he0), one_mul]
  have hp_e : (polDegree (P.t cl) ep.e : F) * ep.e⁻¹ ∈
      ((P.t cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) := by
    have h1 : (1 : F) ∈ (((P.t cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) *
        (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [inv_mul_cancel₀ (P.t cl).ne_zero]; exact FractionalIdeal.one_mem_one _
    have h1' : (1 : F) ∈ (((P.t cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) :
        Submodule (𝓞 F) F) * ((P.t cl : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) := by
      rwa [← FractionalIdeal.coeToSubmodule_mul]
    have hmul : ((polDegree (P.t cl) ep.e : F) * ep.e⁻¹) * (1 : F) ∈
        (((P.t cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) :
          Submodule (𝓞 F) F) := by
      refine Submodule.mul_induction_on h1' (fun a ha b hb ↦ ?_) (fun _ _ hA hB ↦ by
        rw [mul_add]; exact Submodule.add_mem _ hA hB)
      have hab1 : ((polDegree (P.t cl) ep.e : F) * ep.e⁻¹) * b ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
        (polDegree_mul_inv_e_P_le (P.t cl) ep.he)
          (FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ _) hb)
      obtain ⟨o, ho⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hab1
      rw [show ((polDegree (P.t cl) ep.e : F) * ep.e⁻¹) * (a * b) = o • a by
        rw [Algebra.smul_def, ho]; ring]
      exact Submodule.smul_mem _ o ha
    simpa only [mul_one, FractionalIdeal.mem_coeToSubmodule] using hmul
  have h_lat : ((N : F) * polDegree (P.t cl) ep.e) * y.1 ∈ rmLatIdeal1 (P.t cl) := by
    change _ ∈ (TauCeti.HilbertModular.polarizationCoordinateIdeal (P.t cl) :
      FractionalIdeal (𝓞 F)⁰ F)
    rw [TauCeti.HilbertModular.coe_polarizationCoordinateIdeal]
    have hprod := FractionalIdeal.mul_mem_mul hp_e hy_dual
    rwa [show ((polDegree (P.t cl) ep.e : F) * ep.e⁻¹) * (((N : F) * ep.e) * y.1) =
        ((N : F) * polDegree (P.t cl) ep.e) * y.1 by field_simp [he0]] at hprod
  have h_mem : ((N * polDegree (P.t cl) ep.e : ℕ) : ℤ) • y ∈
      (rmLatIdeal1 (P.t cl)).submoduleOf (rmDualIdeal1 ep.e N) := by
    change (((N * polDegree (P.t cl) ep.e : ℕ) : ℤ) • y.1) ∈ rmLatIdeal1 (P.t cl)
    rw [zsmul_eq_mul]; simpa [Nat.cast_mul] using h_lat
  exact (Submodule.Quotient.mk_eq_zero _).mpr h_mem

lemma evenPhaseOrder_nsmul_zero (ep : ExtParams P 𝔫 cl)
    (x : RMDualIndex1 (P.t cl) ep.e (extEvenLevel F 𝔫)) :
    (extEvenPhaseOrder ep : ℤ) • x = 0 := by
  have h := dualIndex1_nsmul_zero ep (extEvenLevel_ne_zero F 𝔫) x
  rw [show (extEvenPhaseOrder ep : ℤ) = (extEvenLevel F 𝔫 : ℤ) *
      (extEvenLevel F 𝔫 * polDegree (P.t cl) ep.e : ℤ) by
    dsimp [extEvenPhaseOrder]; ring, mul_smul, h, smul_zero]

lemma zsmul_bijective_of_coprime_order {A : Type*} [AddCommGroup A] {M : ℕ}
    (hM : ∀ a : A, (M : ℤ) • a = 0) {c : ℤ} (hcop : IsCoprime c (M : ℤ)) :
    Function.Bijective (fun a : A ↦ c • a) := by
  obtain ⟨u, v, huv⟩ := hcop
  have hinv : ∀ a : A, (u * c) • a = a := fun a ↦ by
    have h1 : (u * c) • a + (v * (M : ℤ)) • a = a := by rw [← add_smul, huv, one_smul]
    have h2 : (v * (M : ℤ)) • a = 0 := by rw [mul_smul, hM a, smul_zero]
    rwa [h2, add_zero] at h1
  refine ⟨fun a b hab ↦ ?_, fun b ↦ ⟨u • b, ?_⟩⟩
  · dsimp only at hab
    calc a = (u * c) • a := (hinv a).symm
      _ = u • (c • a) := mul_smul _ _ _
      _ = u • (c • b) := by rw [hab]
      _ = (u * c) • b := (mul_smul _ _ _).symm
      _ = b := hinv b
  · change c • (u • b) = b
    rw [← mul_smul, mul_comm c u, hinv b]

def twistIndexEquiv {A B : Type*} [AddCommGroup B] {M : ℕ}
    (hM : ∀ b : B, (M : ℤ) • b = 0) {c : ℤ} (hcop : IsCoprime c (M : ℤ)) :
    Equiv.Perm (A × B) :=
  Equiv.prodCongr (Equiv.refl A) (Equiv.ofBijective (fun b : B ↦ c • b)
    (zsmul_bijective_of_coprime_order hM hcop))

lemma zsmul_bijective_aug (ep : ExtParams P 𝔫 cl) :
    let B := rmDualIdeal1 ep.e (ep.r' * ep.r' * 1) ⧸
      (rmLatIdeal1 (P.t cl)).submoduleOf (rmDualIdeal1 ep.e (ep.r' * ep.r' * 1))
    ∀ b : B, (Nat.card (RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1)) : ℤ) • b = 0 := by
  intro B b
  have : Finite (RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1)) := ep.instFiniteAug
  have : Finite (RMThetaIndex (P.t cl) ep.e (ep.r' * ep.r' * 1)) :=
    Finite.of_injective (fun a ↦ ((a, 0) : RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1)))
      fun _ _ h ↦ (Prod.mk.inj h).1
  have : Finite B := Finite.of_injective (fun y : B ↦ ((0, y) : RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1)))
    fun _ _ h ↦ (Prod.mk.inj h).2
  let inst0 := Fintype.ofFinite (RMThetaIndex (P.t cl) ep.e (ep.r' * ep.r' * 1))
  let inst1 := Fintype.ofFinite (RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1))
  let inst2 := Fintype.ofFinite B
  have h1 : @Fintype.card B inst2 ∣ Nat.card (RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1)) := by
    rw [Nat.card_eq_fintype_card]
    have hcard_prod : @Fintype.card (RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1)) inst1 =
        @Fintype.card (RMThetaIndex (P.t cl) ep.e (ep.r' * ep.r' * 1)) inst0 *
          @Fintype.card B inst2 := by
      convert @Fintype.card_prod _ _ inst0 inst2
    rw [hcard_prod]; exact dvd_mul_left _ _
  obtain ⟨q, hq⟩ := h1
  rw [hq, Nat.cast_mul, mul_smul]
  have hq_smul : (@Fintype.card B inst2 : ℤ) • ((q : ℤ) • b) =
      (q : ℤ) • ((@Fintype.card B inst2 : ℤ) • b) := smul_comm _ _ _
  have hcard : (@Fintype.card B inst2 : ℤ) • b = 0 := by
    rw [natCast_zsmul]; exact @card_nsmul_eq_zero B _ inst2 b
  rw [hq_smul, hcard, smul_zero]

/-- Coordinate index permutation on `ExtIndex ep` induced by `σ : Gal(K_ext ep / ℚ)`. -/
def galIndexPerm (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ)) : Equiv.Perm (ExtIndex ep) :=
  let c : ℤ := (galCycloChar ep σ : ℤ)
  have hcop_m : IsCoprime c (m_ext ep : ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by
    simpa [c] using galCycloChar_coprime ep σ)
  have hcop_aug : IsCoprime c (Nat.card (RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1)) : ℤ) := by
    obtain ⟨q, hq⟩ := augOrder_dvd_m_ext ep
    have h1 : IsCoprime c ((Nat.card (RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1)) : ℤ) * (q : ℤ)) := by
      exact_mod_cast (show m_ext ep = _ from hq) ▸ hcop_m
    exact h1.of_mul_right_left
  have hcop_ev : IsCoprime c (extEvenPhaseOrder ep : ℤ) := by
    obtain ⟨q, hq⟩ := extEvenPhaseOrder_dvd_m_ext ep
    have h1 : IsCoprime c ((extEvenPhaseOrder ep : ℤ) * (q : ℤ)) := by
      exact_mod_cast (show m_ext ep = _ from hq) ▸ hcop_m
    exact h1.of_mul_right_left
  have hcop_sep : IsCoprime c (extSepPhaseOrder ep : ℤ) := by
    obtain ⟨q, hq⟩ := extSepPhaseOrder_dvd_m_ext ep
    have h1 : IsCoprime c ((extSepPhaseOrder ep : ℤ) * (q : ℤ)) := by
      exact_mod_cast (show m_ext ep = _ from hq) ▸ hcop_m
    exact h1.of_mul_right_left
  have hrb : ep.r * ep.r * 1 ≠ 0 := mul_ne_zero (mul_ne_zero ep.hr.pos.ne' ep.hr.pos.ne') one_ne_zero
  have hrc : ep.r ^ ep.i * (ep.r * ep.r * 1) ≠ 0 := mul_ne_zero (pow_ne_zero _ ep.hr.pos.ne') hrb
  have hcop_base : IsCoprime c (ep.r * ep.r * 1 * polDegree (P.t cl) ep.e : ℤ) := by
    have hdvd : (extSepPhaseOrder ep : ℤ) =
        (ep.r * ep.r * 1 * polDegree (P.t cl) ep.e : ℤ) * (4 * ep.r ^ (2 * ep.i) : ℤ) := by
      dsimp [extSepPhaseOrder, ExtParams.r']; ring
    exact (hdvd ▸ hcop_sep).of_mul_right_left
  have hcop_cut : IsCoprime c (ep.r ^ ep.i * (ep.r * ep.r * 1) * polDegree (P.t cl) ep.e : ℤ) := by
    have hdvd : (extSepPhaseOrder ep : ℤ) =
        (ep.r ^ ep.i * (ep.r * ep.r * 1) * polDegree (P.t cl) ep.e : ℤ) * (4 * ep.r ^ ep.i : ℤ) := by
      dsimp [extSepPhaseOrder, ExtParams.r']; ring
    exact (hdvd ▸ hcop_sep).of_mul_right_left
  let e_pair : Equiv.Perm (ExtLevelPair ep) :=
    Equiv.prodCongr (twistIndexEquiv (dualIndex1_nsmul_zero ep hrb) hcop_base)
      (twistIndexEquiv (dualIndex1_nsmul_zero ep hrc) hcop_cut)
  Equiv.sumCongr
    (Equiv.sumCongr (twistIndexEquiv (zsmul_bijective_aug ep) hcop_aug) (Equiv.refl Unit))
    (Equiv.sumCongr (twistIndexEquiv (evenPhaseOrder_nsmul_zero ep) hcop_ev)
      (Equiv.prodCongr e_pair e_pair))

@[simp]
lemma galIndexPerm_denom (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ)) :
    galIndexPerm ep σ (Sum.inl (Sum.inl 0)) = Sum.inl (Sum.inl 0) := by
  change Sum.inl (Sum.inl (((0 : RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1)).1),
    (galCycloChar ep σ : ℤ) • (0 : RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1)).2)) = _
  simp

@[simp]
lemma galIndexPerm_augE0 (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ)) :
    galIndexPerm ep σ (Sum.inl (Sum.inr ())) = Sum.inl (Sum.inr ()) := rfl

end IndexPerm

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
