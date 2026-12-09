module

public import Lib.HilbertModularForms.Analytic.GroupRing
public import Lib.HilbertModularForms.Analytic.HeckeQExp
import Lib.HilbertModularForms.Hecke.QExpCompat
import Mathlib.Tactic.TypeStar

/-!
# Stability of group-ring modular and cusp forms under `levelRaiseQ` and `heckeQ`

Proves:
* Unconditional stability of `formsOver`, `cuspFormsOver`, `formsOverChar`, and `cuspFormsOverChar`
  under `levelRaiseQ`.
* Unconditional stability of `formsOver`, `cuspFormsOver`, `formsOverChar`, and `cuspFormsOverChar`
  under `heckeQ` at primes dividing the level (`U_𝔮`).
* Stability of `formsOverChar` and `cuspFormsOverChar` under `heckeQ` at all primes `𝔮` (`k ≥ 1`)
  under an explicit specialization hypothesis (zero import of `FiniteDim`).
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem levelRaiseQ_mem_formsOver (P : PolarizationData F) {k : ℤ} {𝔫 𝔮 : (Ideal (𝓞 F))⁰}
    {A : Type*} [CommRing A] {c : QExpansion F A} (hc : c ∈ formsOver P k (K1 𝔫) A) :
    levelRaiseQ 𝔮 c ∈ formsOver P k (K1 (𝔫 * 𝔮)) A := by
  induction hc using Submodule.span_induction with
  | mem _ hy =>
    rcases hy with ⟨x, hx, rfl⟩
    rw [← levelRaiseQ_map]
    refine Submodule.subset_span ⟨levelRaiseQ 𝔮 x, ?_, rfl⟩
    obtain ⟨f, hf, hfq⟩ := (mem_qExpImage_iff P k (ModularForms_le_holomorphic k (K1 𝔫))).mp hx
    exact (mem_qExpImage_iff P k (ModularForms_le_holomorphic k (K1 (𝔫 * 𝔮)))).mpr
      ⟨levelRaise k 𝔮 f, levelRaise_mem hf, by rw [qExp_levelRaise P hf, hfq, levelRaiseQ_map]⟩
  | zero => simp
  | add _ _ _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
  | smul a _ _ h => rw [map_smul]; exact Submodule.smul_mem _ a h

theorem levelRaiseQ_mem_cuspFormsOver (P : PolarizationData F) {k : ℤ} {𝔫 𝔮 : (Ideal (𝓞 F))⁰}
    {A : Type*} [CommRing A] {c : QExpansion F A} (hc : c ∈ cuspFormsOver P k (K1 𝔫) A) :
    levelRaiseQ 𝔮 c ∈ cuspFormsOver P k (K1 (𝔫 * 𝔮)) A := by
  induction hc using Submodule.span_induction with
  | mem _ hy =>
    rcases hy with ⟨x, hx, rfl⟩
    rw [← levelRaiseQ_map]
    refine Submodule.subset_span ⟨levelRaiseQ 𝔮 x, ?_, rfl⟩
    obtain ⟨f, hf, hfq⟩ := (mem_qExpImage_iff P k
      ((CuspForms_le_ModularForms k (K1 𝔫)).trans (ModularForms_le_holomorphic k (K1 𝔫)))).mp hx
    exact (mem_qExpImage_iff P k ((CuspForms_le_ModularForms k (K1 (𝔫 * 𝔮))).trans
        (ModularForms_le_holomorphic k (K1 (𝔫 * 𝔮))))).mpr
      ⟨levelRaise k 𝔮 f, levelRaise_mem_CuspForms hf,
        by rw [qExp_levelRaise P hf.1, hfq, levelRaiseQ_map]⟩
  | zero => simp
  | add _ _ _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
  | smul a _ _ h => rw [map_smul]; exact Submodule.smul_mem _ a h

theorem levelRaiseQ_mem_formsOverChar (P : PolarizationData F) {k : ℤ} {𝔫 𝔮 : (Ideal (𝓞 F))⁰}
    {A : Type*} [CommRing A] {ψ : NarrowRayClassGroup 𝔫 →* Aˣ} {c : QExpansion F A}
    (hc : c ∈ formsOverChar P k 𝔫 A ψ) :
    levelRaiseQ 𝔮 c ∈
      formsOverChar P k (𝔫 * 𝔮) A (ψ.comp (classMap (narrowRayModulus_dvd_mul 𝔫 𝔮))) := by
  rw [mem_formsOverChar_iff] at hc ⊢
  refine ⟨levelRaiseQ_mem_formsOver P hc.1, fun φ ↦ ?_⟩
  rw [levelRaiseQ_map]
  obtain ⟨f, hf, hfq⟩ := (mem_qExpImage_iff P k
    ((ModularFormsChar_le k 𝔫 _).trans (ModularForms_le_holomorphic k (K1 𝔫)))).mp (hc.2 φ)
  refine (mem_qExpImage_iff P k
    ((ModularFormsChar_le k (𝔫 * 𝔮) _).trans (ModularForms_le_holomorphic k (K1 (𝔫 * 𝔮))))).mpr
    ⟨levelRaise k 𝔮 f, ?_, by rw [qExp_levelRaise P hf.1, hfq]⟩
  simpa [MonoidHom.comp_assoc] using levelRaise_mem_char hf

theorem levelRaiseQ_mem_cuspFormsOverChar (P : PolarizationData F) {k : ℤ} {𝔫 𝔮 : (Ideal (𝓞 F))⁰}
    {A : Type*} [CommRing A] {ψ : NarrowRayClassGroup 𝔫 →* Aˣ} {c : QExpansion F A}
    (hc : c ∈ cuspFormsOverChar P k 𝔫 A ψ) :
    levelRaiseQ 𝔮 c ∈
      cuspFormsOverChar P k (𝔫 * 𝔮) A (ψ.comp (classMap (narrowRayModulus_dvd_mul 𝔫 𝔮))) := by
  refine ⟨levelRaiseQ_mem_cuspFormsOver P hc.1, (Submodule.mem_iInf _).2 fun φ ↦ ?_⟩
  change QExpansion.map φ (levelRaiseQ 𝔮 c) ∈
    qExpImage P k (CuspFormsChar k (𝔫 * 𝔮)
      ((Units.map φ.toMonoidHom).comp (ψ.comp (classMap (narrowRayModulus_dvd_mul 𝔫 𝔮)))))
  rw [levelRaiseQ_map]
  obtain ⟨f, hf, hfq⟩ := (mem_qExpImage_iff P k
    ((CuspFormsChar_le_ModularFormsChar k 𝔫 _).trans
      ((ModularFormsChar_le k 𝔫 _).trans (ModularForms_le_holomorphic k (K1 𝔫))))).mp
    ((Submodule.mem_iInf _).1 hc.2 φ)
  refine (mem_qExpImage_iff P k ((CuspFormsChar_le_ModularFormsChar k (𝔫 * 𝔮) _).trans
    ((ModularFormsChar_le k (𝔫 * 𝔮) _).trans (ModularForms_le_holomorphic k (K1 (𝔫 * 𝔮)))))).mpr
    ⟨levelRaise k 𝔮 f, ⟨?_, (levelRaise_mem_CuspForms ⟨hf.1.1, hf.2⟩).2⟩,
      by rw [qExp_levelRaise P hf.1.1, hfq]; rfl⟩
  simpa [MonoidHom.comp_assoc] using levelRaise_mem_char hf.1

/-- Unconditional stability of `formsOver` under `U_𝔮` (`𝔮 ∣ 𝔫`). -/
theorem heckeQ_mem_formsOver_of_dvd (P : PolarizationData F) {k : ℤ} {𝔫 𝔮 : (Ideal (𝓞 F))⁰}
    (h𝔮 : 𝔮.1.IsPrime) (hdvd : 𝔮.1 ∣ 𝔫.1) {A : Type*} [CommRing A]
    (ψ : NarrowRayClassGroup 𝔫 →* Aˣ) {c : QExpansion F A} (hc : c ∈ formsOver P k (K1 𝔫) A) :
    heckeQ k 𝔫 ψ 𝔮 c ∈ formsOver P k (K1 𝔫) A := by
  have hchar : charOnIdeal ψ 𝔮.1 = 0 :=
    charOnIdeal_eq_zero_of_not_coprime ψ (not_mem_integralIdealsPrimeTo_of_dvd h𝔮 hdvd)
  have hcharZ : charOnIdeal (1 : NarrowRayClassGroup 𝔫 →* ℤˣ) 𝔮.1 = 0 :=
    charOnIdeal_eq_zero_of_not_coprime _ (not_mem_integralIdealsPrimeTo_of_dvd h𝔮 hdvd)
  induction hc using Submodule.span_induction with
  | mem _ hy =>
    rcases hy with ⟨x, hx, rfl⟩
    let y : QExpansion F ℤ := heckeQ k 𝔫 (1 : NarrowRayClassGroup 𝔫 →* ℤˣ) 𝔮 x
    have hy_eq : heckeQ k 𝔫 ψ 𝔮 (QExpansion.map (Int.castRingHom A) x) =
        QExpansion.map (Int.castRingHom A) y := by
      ext <;> simp [y, heckeQ, QExpansion.map, QExpansion.coeff, QExpansion.const, hchar, hcharZ]
    rw [hy_eq]; refine Submodule.subset_span ⟨y, ?_, rfl⟩
    obtain ⟨f, hf, hfq⟩ := (mem_qExpImage_iff P k (ModularForms_le_holomorphic k (K1 𝔫))).mp hx
    refine (mem_qExpImage_iff P k (ModularForms_le_holomorphic k (K1 𝔫))).mpr
      ⟨heckeU k 𝔫 𝔮 f, heckeU_mem_ModularForms hf, ?_⟩
    rw [qExp_heckeU_of_dvd P h𝔮 hdvd hf, hfq]
    ext <;> simp [y, heckeQ, QExpansion.map, QExpansion.coeff, QExpansion.const, hcharZ]
  | zero => simp
  | add _ _ _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
  | smul a _ _ h => rw [map_smul]; exact Submodule.smul_mem _ a h

/-- Unconditional stability of `cuspFormsOver` under `U_𝔮` (`𝔮 ∣ 𝔫`). -/
theorem heckeQ_mem_cuspFormsOver_of_dvd (P : PolarizationData F) {k : ℤ} {𝔫 𝔮 : (Ideal (𝓞 F))⁰}
    (h𝔮 : 𝔮.1.IsPrime) (hdvd : 𝔮.1 ∣ 𝔫.1) {A : Type*} [CommRing A]
    (ψ : NarrowRayClassGroup 𝔫 →* Aˣ) {c : QExpansion F A}
    (hc : c ∈ cuspFormsOver P k (K1 𝔫) A) :
    heckeQ k 𝔫 ψ 𝔮 c ∈ cuspFormsOver P k (K1 𝔫) A := by
  have hchar : charOnIdeal ψ 𝔮.1 = 0 :=
    charOnIdeal_eq_zero_of_not_coprime ψ (not_mem_integralIdealsPrimeTo_of_dvd h𝔮 hdvd)
  have hcharZ : charOnIdeal (1 : NarrowRayClassGroup 𝔫 →* ℤˣ) 𝔮.1 = 0 :=
    charOnIdeal_eq_zero_of_not_coprime _ (not_mem_integralIdealsPrimeTo_of_dvd h𝔮 hdvd)
  induction hc using Submodule.span_induction with
  | mem _ hy =>
    rcases hy with ⟨x, hx, rfl⟩
    let y : QExpansion F ℤ := heckeQ k 𝔫 (1 : NarrowRayClassGroup 𝔫 →* ℤˣ) 𝔮 x
    have hy_eq : heckeQ k 𝔫 ψ 𝔮 (QExpansion.map (Int.castRingHom A) x) =
        QExpansion.map (Int.castRingHom A) y := by
      ext <;> simp [y, heckeQ, QExpansion.map, QExpansion.coeff, QExpansion.const, hchar, hcharZ]
    rw [hy_eq]; refine Submodule.subset_span ⟨y, ?_, rfl⟩
    obtain ⟨f, hf, hfq⟩ := (mem_qExpImage_iff P k
      ((CuspForms_le_ModularForms k (K1 𝔫)).trans (ModularForms_le_holomorphic k (K1 𝔫)))).mp hx
    refine (mem_qExpImage_iff P k
      ((CuspForms_le_ModularForms k (K1 𝔫)).trans (ModularForms_le_holomorphic k (K1 𝔫)))).mpr
      ⟨heckeU k 𝔫 𝔮 f, heckeU_mem_CuspForms hf, ?_⟩
    rw [qExp_heckeU_of_dvd P h𝔮 hdvd hf.1, hfq]
    ext <;> simp [y, heckeQ, QExpansion.map, QExpansion.coeff, QExpansion.const, hcharZ]
  | zero => simp
  | add _ _ _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
  | smul a _ _ h => rw [map_smul]; exact Submodule.smul_mem _ a h

/-- Specialization stability: `heckeQ` preserves the `ℂ`-specialization condition of
`formsOverChar` for every prime `𝔮` and weight `k ≥ 1`. -/
theorem heckeQ_map_mem_qExpImage_ModularFormsChar (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫 𝔮 : (Ideal (𝓞 F))⁰} (h𝔮 : 𝔮.1.IsPrime) {A : Type*} [CommRing A]
    {ψ : NarrowRayClassGroup 𝔫 →* Aˣ} {c : QExpansion F A} (hc : c ∈ formsOverChar P k 𝔫 A ψ)
    (φ : A →+* ℂ) :
    QExpansion.map φ (heckeQ k 𝔫 ψ 𝔮 c) ∈
      qExpImage P k (ModularFormsChar k 𝔫 ((Units.map φ.toMonoidHom).comp ψ)) := by
  rw [heckeQ_map]
  obtain ⟨f, hf, hfq⟩ := (mem_qExpImage_iff P k
    ((ModularFormsChar_le k 𝔫 _).trans (ModularForms_le_holomorphic k (K1 𝔫)))).mp
    (((mem_formsOverChar_iff P k 𝔫).mp hc).2 φ)
  exact (mem_qExpImage_iff P k
    ((ModularFormsChar_le k 𝔫 _).trans (ModularForms_le_holomorphic k (K1 𝔫)))).mpr
    ⟨heckeT k 𝔫 𝔮 f, heckeT_mem_ModularFormsChar hf, by rw [qExp_heckeT P hk h𝔮 hf, hfq]⟩

/-- Specialization stability: `heckeQ` preserves the `ℂ`-specialization condition of
`cuspFormsOverChar` for every prime `𝔮` and weight `k ≥ 1`. -/
theorem heckeQ_map_mem_qExpImage_CuspFormsChar (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫 𝔮 : (Ideal (𝓞 F))⁰} (h𝔮 : 𝔮.1.IsPrime) {A : Type*} [CommRing A]
    {ψ : NarrowRayClassGroup 𝔫 →* Aˣ} {c : QExpansion F A} (hc : c ∈ cuspFormsOverChar P k 𝔫 A ψ)
    (φ : A →+* ℂ) :
    QExpansion.map φ (heckeQ k 𝔫 ψ 𝔮 c) ∈
      qExpImage P k (CuspFormsChar k 𝔫 ((Units.map φ.toMonoidHom).comp ψ)) := by
  rw [heckeQ_map]
  obtain ⟨f, hf, hfq⟩ := (mem_qExpImage_iff P k
    ((CuspFormsChar_le_ModularFormsChar k 𝔫 _).trans
      ((ModularFormsChar_le k 𝔫 _).trans (ModularForms_le_holomorphic k (K1 𝔫))))).mp
    ((Submodule.mem_iInf _).1 hc.2 φ)
  exact (mem_qExpImage_iff P k ((CuspFormsChar_le_ModularFormsChar k 𝔫 _).trans
    ((ModularFormsChar_le k 𝔫 _).trans (ModularForms_le_holomorphic k (K1 𝔫))))).mpr
    ⟨heckeT k 𝔫 𝔮 f, heckeT_mem_CuspFormsChar hf, by rw [qExp_heckeT P hk h𝔮 hf.1, hfq]; rfl⟩

/-- Unconditional stability of `formsOverChar` under `U_𝔮` (`𝔮 ∣ 𝔫`, `k ≥ 1`). -/
theorem heckeQ_mem_formsOverChar_of_dvd (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫 𝔮 : (Ideal (𝓞 F))⁰} (h𝔮 : 𝔮.1.IsPrime) (hdvd : 𝔮.1 ∣ 𝔫.1) {A : Type*} [CommRing A]
    {ψ : NarrowRayClassGroup 𝔫 →* Aˣ} {c : QExpansion F A} (hc : c ∈ formsOverChar P k 𝔫 A ψ) :
    heckeQ k 𝔫 ψ 𝔮 c ∈ formsOverChar P k 𝔫 A ψ :=
  (mem_formsOverChar_iff P k 𝔫).mpr
    ⟨heckeQ_mem_formsOver_of_dvd P h𝔮 hdvd ψ hc.1,
      fun φ ↦ heckeQ_map_mem_qExpImage_ModularFormsChar P hk h𝔮 hc φ⟩

/-- Unconditional stability of `cuspFormsOverChar` under `U_𝔮` (`𝔮 ∣ 𝔫`, `k ≥ 1`). -/
theorem heckeQ_mem_cuspFormsOverChar_of_dvd (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫 𝔮 : (Ideal (𝓞 F))⁰} (h𝔮 : 𝔮.1.IsPrime) (hdvd : 𝔮.1 ∣ 𝔫.1) {A : Type*} [CommRing A]
    {ψ : NarrowRayClassGroup 𝔫 →* Aˣ} {c : QExpansion F A}
    (hc : c ∈ cuspFormsOverChar P k 𝔫 A ψ) :
    heckeQ k 𝔫 ψ 𝔮 c ∈ cuspFormsOverChar P k 𝔫 A ψ :=
  ⟨heckeQ_mem_cuspFormsOver_of_dvd P h𝔮 hdvd ψ hc.1,
    (Submodule.mem_iInf _).2 fun φ ↦ heckeQ_map_mem_qExpImage_CuspFormsChar P hk h𝔮 hc φ⟩

/-- Stability of `formsOverChar` under `heckeQ` at any prime `𝔮` (`k ≥ 1`), assuming the
specialization principle for `formsOver P k (K1 𝔫) A`. -/
theorem heckeQ_mem_formsOverChar (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫 𝔮 : (Ideal (𝓞 F))⁰} (h𝔮 : 𝔮.1.IsPrime) {A : Type*} [CommRing A]
    {ψ : NarrowRayClassGroup 𝔫 →* Aˣ}
    (hspec : ∀ d : QExpansion F A,
      (∀ φ : A →+* ℂ, QExpansion.map φ d ∈
        qExpImage P k (ModularFormsChar k 𝔫 ((Units.map φ.toMonoidHom).comp ψ))) →
      d ∈ formsOver P k (K1 𝔫) A)
    {c : QExpansion F A} (hc : c ∈ formsOverChar P k 𝔫 A ψ) :
    heckeQ k 𝔫 ψ 𝔮 c ∈ formsOverChar P k 𝔫 A ψ :=
  (mem_formsOverChar_iff P k 𝔫).mpr
    ⟨hspec _ (heckeQ_map_mem_qExpImage_ModularFormsChar P hk h𝔮 hc),
      heckeQ_map_mem_qExpImage_ModularFormsChar P hk h𝔮 hc⟩

/-- Stability of `cuspFormsOverChar` under `heckeQ` at any prime `𝔮` (`k ≥ 1`), assuming the
specialization principle for `cuspFormsOver P k (K1 𝔫) A`. -/
theorem heckeQ_mem_cuspFormsOverChar (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫 𝔮 : (Ideal (𝓞 F))⁰} (h𝔮 : 𝔮.1.IsPrime) {A : Type*} [CommRing A]
    {ψ : NarrowRayClassGroup 𝔫 →* Aˣ}
    (hspec : ∀ d : QExpansion F A,
      (∀ φ : A →+* ℂ, QExpansion.map φ d ∈
        qExpImage P k (CuspFormsChar k 𝔫 ((Units.map φ.toMonoidHom).comp ψ))) →
      d ∈ cuspFormsOver P k (K1 𝔫) A)
    {c : QExpansion F A} (hc : c ∈ cuspFormsOverChar P k 𝔫 A ψ) :
    heckeQ k 𝔫 ψ 𝔮 c ∈ cuspFormsOverChar P k 𝔫 A ψ :=
  ⟨hspec _ (heckeQ_map_mem_qExpImage_CuspFormsChar P hk h𝔮 hc),
    (Submodule.mem_iInf _).2 (heckeQ_map_mem_qExpImage_CuspFormsChar P hk h𝔮 hc)⟩

end Lib.HilbertModularForms
