module

public import Lib.HilbertModularForms.Hecke.CosetDecomp
public import Lib.HilbertModularForms.Hecke.Ordinary
import Lib.HilbertModularForms.Hecke.Commutative
import Lib.HilbertModularForms.Hecke.GroupRingHecke
import Mathlib.Tactic.TypeStar

/-!
# `p`-stabilization of Hilbert modular forms and ordinary compatibility (DK §8.4–8.5)

Defines single-prime stabilization `stabilizeAt 𝔭 β := id - β • levelRaiseQ 𝔭` and multi-prime
stabilization `stabilizeFinset S β` passing from level `𝔫` to `levelMulFinset 𝔫 S = 𝔫 · ∏_{𝔭 ∈ S} 𝔭`.

## Main results

* `ModularFormsChar_le_mul`, `formsOverChar_le_mul`, `cuspFormsOverChar_le_mul`,
  `stabilizeAt_mem_formsOverChar`, `stabilizeAt_mem_cuspFormsOverChar`.
* `heckeQ_eq_heckeQ_mul_add_levelRaiseQ`: `T_𝔭 = U_𝔭 + ψ(𝔭) (N 𝔭)^{k-1} (· | 𝔭)`.
* `heckeQ_stabilizeAt_eigenvalue`: `U_𝔭 (f - β · f|𝔭) = α · (f - β · f|𝔭)` when `T_𝔭 f = (α+β)f`,
  `αβ = ψ(𝔭) (N 𝔭)^{k-1}`.
* `heckeQ_sub_smul_eq_smul_stabilizeAt`: `(U_𝔭 - α) f = β · (f - α · f|𝔭)`.
* Ordinary compatibility (DK §8.4 `L3343–3395`): `ordProjQ_stabilizeAt_eq_self`,
  `ordProjQ_stabilizeAt_nonunit_eq_zero`, `ordProjQ_eq_smul_stabilizeAt`,
  `ordProjQ_sub_smul_eq_zero`, `ordProjQ_sub_smul_of_isUnit`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F]

/-! ### Single-prime and multi-prime stabilization definitions -/

/-- Single-prime `𝔭`-stabilization `c ↦ c - β • levelRaiseQ 𝔭 c` on `QExpansion F A`. -/
def stabilizeAt {A : Type*} [CommRing A] (𝔭 : (Ideal (𝓞 F))⁰) (β : A) :
    Module.End A (QExpansion F A) :=
  LinearMap.id - β • levelRaiseQ 𝔭

/-- Level ideal `𝔫 * ∏_{𝔭 ∈ S} 𝔭` obtained by multiplying `𝔫` by all primes in `S`. -/
def levelMulFinset (𝔫 : (Ideal (𝓞 F))⁰) (S : Finset (HeightOneSpectrum (𝓞 F))) :
    (Ideal (𝓞 F))⁰ :=
  𝔫 * ∏ 𝔭 ∈ S, (⟨𝔭.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔭.ne_bot⟩ : (Ideal (𝓞 F))⁰)

theorem stabilizeAt_apply {A : Type*} [CommRing A] (𝔭 : (Ideal (𝓞 F))⁰) (β : A)
    (c : QExpansion F A) :
    stabilizeAt 𝔭 β c = c - β • levelRaiseQ 𝔭 c := rfl

theorem stabilizeAt_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (𝔭 : (Ideal (𝓞 F))⁰) (β : A) (c : QExpansion F A) :
    QExpansion.map φ (stabilizeAt 𝔭 β c) = stabilizeAt 𝔭 (φ β) (QExpansion.map φ c) := by
  simp only [stabilizeAt_apply, map_sub]
  congr 1
  rw [← QExpansion.mapSemilinear_apply, (QExpansion.mapSemilinear φ).map_smulₛₗ,
    QExpansion.mapSemilinear_apply, levelRaiseQ_map]

theorem stabilizeAt_comm {A : Type*} [CommRing A] (𝔭₁ 𝔭₂ : (Ideal (𝓞 F))⁰) (β₁ β₂ : A) :
    Commute (stabilizeAt (F := F) 𝔭₁ β₁) (stabilizeAt 𝔭₂ β₂) :=
  LinearMap.ext fun c ↦ by
    change stabilizeAt 𝔭₁ β₁ (stabilizeAt 𝔭₂ β₂ c) = stabilizeAt 𝔭₂ β₂ (stabilizeAt 𝔭₁ β₁ c)
    simp only [stabilizeAt_apply, map_sub, map_smul, smul_sub, smul_comm β₁ β₂]
    have hcomm : levelRaiseQ 𝔭₁ (levelRaiseQ 𝔭₂ c) = levelRaiseQ 𝔭₂ (levelRaiseQ 𝔭₁ c) :=
      LinearMap.congr_fun (levelRaiseQ_comm 𝔭₁ 𝔭₂).eq c
    rw [hcomm]
    abel

/-- Multi-prime stabilization `∏_{𝔭 ∈ S} (id - β 𝔭 • levelRaiseQ 𝔭)` on `QExpansion F A`. -/
def stabilizeFinset {A : Type*} [CommRing A] (S : Finset (HeightOneSpectrum (𝓞 F)))
    (β : HeightOneSpectrum (𝓞 F) → A) : Module.End A (QExpansion F A) :=
  S.noncommProd
    (fun 𝔭 ↦ stabilizeAt ⟨𝔭.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔭.ne_bot⟩ (β 𝔭))
    (fun _ _ _ _ _ ↦ stabilizeAt_comm _ _ _ _)

/-! ### Formal `T_𝔭` / `U_𝔭` / `stabilizeAt` algebraic identities -/

/-- Relating `T_𝔭` at level `𝔫` to `U_𝔭` at level `𝔫 * 𝔭`:
`T_𝔭 c = U_𝔭 c + charOnIdeal ψ 𝔭 * (N 𝔭)^{(k-1).toNat} • levelRaiseQ 𝔭 c`. -/
theorem heckeQ_eq_heckeQ_mul_add_levelRaiseQ {A : Type*} [CommRing A] (k : ℤ)
    {𝔫 𝔭 : (Ideal (𝓞 F))⁰} (h𝔭 : 𝔭.1.IsPrime) (ψ : NarrowRayClassGroup 𝔫 →* Aˣ)
    (c : QExpansion F A) :
    heckeQ k 𝔫 ψ 𝔭 c =
      heckeQ k (𝔫 * 𝔭) (ψ.comp (classMap (narrowRayModulus_dvd_mul 𝔫 𝔭))) 𝔭 c +
        (charOnIdeal ψ 𝔭.1 * (Ideal.absNorm 𝔭.1 : A) ^ (k - 1).toNat) • levelRaiseQ 𝔭 c := by
  classical
  have hchar0 : charOnIdeal (ψ.comp (classMap (narrowRayModulus_dvd_mul 𝔫 𝔭))) 𝔭.1 = 0 := by
    apply charOnIdeal_eq_zero_of_not_coprime
    intro hmem
    have hsup : 𝔭.1 ⊔ (𝔫 * 𝔭).1 = ⊤ :=
      (Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp hmem)).2
    have hle : (𝔫 * 𝔭).1 ≤ 𝔭.1 := Ideal.le_of_dvd (dvd_mul_left 𝔭.1 𝔫.1)
    exact h𝔭.ne_top (by rw [← hsup, sup_eq_left.mpr hle])
  ext 𝔪
  · simp only [heckeQ, levelRaiseQ, LinearMap.coe_mk, AddHom.coe_mk, QExpansion.coeff,
      Prod.fst_add, Pi.add_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, hchar0, zero_mul,
      ite_self, add_zero]
    split_ifs <;> ring
  · simp [heckeQ, levelRaiseQ, QExpansion.const, hchar0]

/-- `U_𝔭`-eigenvalue of a single-prime stabilization: if `T_𝔭 c = (α + β) • c` and
`α * β = charOnIdeal ψ 𝔭 * (N 𝔭)^{(k-1).toNat}`, then `U_𝔭 (stabilizeAt 𝔭 β c) = α • stabilizeAt 𝔭 β c`. -/
theorem heckeQ_stabilizeAt_eigenvalue {A : Type*} [CommRing A] (k : ℤ) {𝔫 𝔭 : (Ideal (𝓞 F))⁰}
    (h𝔭 : 𝔭.1.IsPrime) (ψ : NarrowRayClassGroup 𝔫 →* Aˣ) {c : QExpansion F A} {α β : A}
    (heig : heckeQ k 𝔫 ψ 𝔭 c = (α + β) • c)
    (hdet : α * β = charOnIdeal ψ 𝔭.1 * (Ideal.absNorm 𝔭.1 : A) ^ (k - 1).toNat) :
    heckeQ k (𝔫 * 𝔭) (ψ.comp (classMap (narrowRayModulus_dvd_mul 𝔫 𝔭))) 𝔭 (stabilizeAt 𝔭 β c) =
      α • stabilizeAt 𝔭 β c := by
  let ψ' := ψ.comp (classMap (narrowRayModulus_dvd_mul 𝔫 𝔭))
  have hU : heckeQ k (𝔫 * 𝔭) ψ' 𝔭 c = (α + β) • c - (α * β) • levelRaiseQ 𝔭 c := by
    have h := heckeQ_eq_heckeQ_mul_add_levelRaiseQ k h𝔭 ψ c
    rw [heig, ← hdet] at h
    exact eq_sub_of_add_eq h.symm
  rw [stabilizeAt_apply, map_sub, map_smul, hU,
    heckeQ_levelRaiseQ_self k h𝔭 (dvd_mul_left 𝔭.1 𝔫.1) ψ' c, add_smul, smul_sub, mul_smul]
  abel

/-- `(U_𝔭 - α) c = β • stabilizeAt 𝔭 α c` (key identity for DK §8.4 `L3360` and `L3368`). -/
theorem heckeQ_sub_smul_eq_smul_stabilizeAt {A : Type*} [CommRing A] (k : ℤ)
    {𝔫 𝔭 : (Ideal (𝓞 F))⁰} (h𝔭 : 𝔭.1.IsPrime) (ψ : NarrowRayClassGroup 𝔫 →* Aˣ)
    {c : QExpansion F A} {α β : A}
    (heig : heckeQ k 𝔫 ψ 𝔭 c = (α + β) • c)
    (hdet : α * β = charOnIdeal ψ 𝔭.1 * (Ideal.absNorm 𝔭.1 : A) ^ (k - 1).toNat) :
    heckeQ k (𝔫 * 𝔭) (ψ.comp (classMap (narrowRayModulus_dvd_mul 𝔫 𝔭))) 𝔭 c - α • c =
      β • stabilizeAt 𝔭 α c := by
  have h := heckeQ_eq_heckeQ_mul_add_levelRaiseQ k h𝔭 ψ c
  rw [heig, ← hdet] at h
  have hU : heckeQ k (𝔫 * 𝔭) (ψ.comp (classMap (narrowRayModulus_dvd_mul 𝔫 𝔭))) 𝔭 c =
      (α + β) • c - (α * β) • levelRaiseQ 𝔭 c := eq_sub_of_add_eq h.symm
  rw [hU, stabilizeAt_apply, add_smul, smul_sub, mul_comm α β, mul_smul]
  abel

theorem heckeQ_stabilizeAt_comm_of_ne {A : Type*} [CommRing A] (k : ℤ)
    {𝔫 𝔭 𝔮 : (Ideal (𝓞 F))⁰} (h𝔭 : 𝔭.1.IsPrime) (h𝔮 : 𝔮.1.IsPrime) (hne : 𝔮 ≠ 𝔭)
    (ψ : NarrowRayClassGroup 𝔫 →* Aˣ) (β : A) (c : QExpansion F A) :
    heckeQ k (𝔫 * 𝔭) (ψ.comp (classMap (narrowRayModulus_dvd_mul 𝔫 𝔭))) 𝔮 (stabilizeAt 𝔭 β c) =
      stabilizeAt 𝔭 β (heckeQ k 𝔫 ψ 𝔮 c) := by
  have hchar : charOnIdeal (ψ.comp (classMap (narrowRayModulus_dvd_mul 𝔫 𝔭))) 𝔮.1 =
      charOnIdeal ψ 𝔮.1 := by
    have hndvd_qp : ¬ 𝔮.1 ∣ 𝔭.1 := fun hd ↦ hne.symm (Subtype.ext ((h𝔭.isMaximal (by
      simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔭.2)).eq_of_le
        h𝔮.ne_top (Ideal.le_of_dvd hd)))
    have hcop_p : IsCoprime 𝔮.1 𝔭.1 := by
      have hmax : 𝔮.1.IsMaximal := h𝔮.isMaximal (by
        simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔮.2)
      rw [Ideal.isCoprime_iff_sup_eq]
      by_contra htop
      exact hndvd_qp (Ideal.dvd_iff_le.mpr (le_sup_right.trans (hmax.eq_of_le htop le_sup_left).ge))
    have hiff : 𝔮.1 ∈ integralIdealsPrimeTo (narrowRayModulus (𝔫 * 𝔭)) ↔
        𝔮.1 ∈ integralIdealsPrimeTo (narrowRayModulus 𝔫) := by
      simp only [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff_sup_eq_top,
        narrowRayModulus_finitePart, Submonoid.coe_mul, ← Ideal.isCoprime_iff_sup_eq]
      exact ⟨fun h ↦ ⟨h.1, h.2.of_mul_right_left⟩, fun h ↦ ⟨h.1, h.2.mul_right hcop_p⟩⟩
    by_cases hmem : 𝔮.1 ∈ integralIdealsPrimeTo (narrowRayModulus 𝔫)
    · have hmem' : 𝔮.1 ∈ integralIdealsPrimeTo (narrowRayModulus (𝔫 * 𝔭)) := hiff.mpr hmem
      simp only [charOnIdeal, hmem, hmem', ↓reduceDIte, MonoidHom.comp_apply]
      congr 2
      rw [classMap_idealClass (narrowRayModulus_dvd_mul 𝔫 𝔭) ⟨𝔮.1, hmem'⟩]
      exact congrArg (idealClass (narrowRayModulus 𝔫))
        (Subtype.ext (coe_integralIdealsPrimeToInclusion _ _))
    · have hmem' : 𝔮.1 ∉ integralIdealsPrimeTo (narrowRayModulus (𝔫 * 𝔭)) := mt hiff.mp hmem
      simp [charOnIdeal, hmem, hmem']
  have heq : heckeQ k (𝔫 * 𝔭) (ψ.comp (classMap (narrowRayModulus_dvd_mul 𝔫 𝔭))) 𝔮 c =
      heckeQ k 𝔫 ψ 𝔮 c := by
    ext <;> simp [heckeQ, hchar]
  rw [stabilizeAt_apply, stabilizeAt_apply, map_sub, map_smul, heq,
    heckeQ_levelRaiseQ_comm_of_ne k h𝔭 h𝔮 hne ψ c]

/-! ### Level-raising inclusions and ordinary compatibility (DK §8.4) -/

section TotallyReal

variable [NumberField.IsTotallyReal F]

theorem ModularFormsChar_le_mul (k : ℤ) (𝔫 𝔮 : (Ideal (𝓞 F))⁰)
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) :
    ModularFormsChar k 𝔫 χ ≤
      ModularFormsChar k (𝔫 * 𝔮) (χ.comp (classMap (narrowRayModulus_dvd_mul 𝔫 𝔮))) := by
  intro f hf
  refine ⟨ModularForms_antitone k (level1_mono F Ideal.mul_le_left) hf.1,
    (Submodule.mem_iInf _).2 fun 𝔞 ↦ ?_⟩
  let 𝔞' : idealsPrimeTo (narrowRayModulus 𝔫) :=
    TauCeti.NumberFieldArithmetic.idealsAwayInclusion F
      (Modulus.support_mono (narrowRayModulus_dvd_mul 𝔫 𝔮)) 𝔞
  have hfd := (Submodule.mem_iInf _).1 hf.2 𝔞'
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    sub_eq_zero] at hfd ⊢
  change diamond (𝔫 * 𝔮) 𝔞 f = _
  rw [diamond, diamond_eq_rightTranslate_scalarGL 𝔞'
    (by rw [toFractionalIdeal_primeToIdele (𝔫 * 𝔮) 𝔞]; simp [𝔞', TauCeti.NumberFieldArithmetic.coe_idealsAwayInclusion])
    (fun v hv ↦ primeToIdele_apply_eq_one (𝔫 * 𝔮) 𝔞 (dvd_mul_of_dvd_left hv 𝔮.1)) hf.1, hfd]
  simp [classMap_rayClassMk, 𝔞']

theorem formsOverChar_le_mul (P : PolarizationData F) (k : ℤ) (𝔫 𝔮 : (Ideal (𝓞 F))⁰)
    (A : Type*) [CommRing A] (ψ : NarrowRayClassGroup 𝔫 →* Aˣ) :
    formsOverChar P k 𝔫 A ψ ≤
      formsOverChar P k (𝔫 * 𝔮) A (ψ.comp (classMap (narrowRayModulus_dvd_mul 𝔫 𝔮))) :=
  inf_le_inf
    (Submodule.span_mono (Set.image_mono fun _ hx ↦
      Submodule.map_mono (Submodule.comap_mono
        (ModularForms_antitone k (level1_mono F Ideal.mul_le_left))) hx))
    (iInf_mono fun φ ↦ Submodule.comap_mono <| Submodule.map_mono <| Submodule.comap_mono <|
      ModularFormsChar_le_mul k 𝔫 𝔮 ((Units.map φ.toMonoidHom).comp ψ))

theorem cuspFormsOverChar_le_mul (P : PolarizationData F) (k : ℤ) (𝔫 𝔮 : (Ideal (𝓞 F))⁰)
    (A : Type*) [CommRing A] (ψ : NarrowRayClassGroup 𝔫 →* Aˣ) :
    cuspFormsOverChar P k 𝔫 A ψ ≤
      cuspFormsOverChar P k (𝔫 * 𝔮) A (ψ.comp (classMap (narrowRayModulus_dvd_mul 𝔫 𝔮))) :=
  inf_le_inf
    (Submodule.span_mono (Set.image_mono fun _ hx ↦
      Submodule.map_mono (Submodule.comap_mono
        (inf_le_inf_right _ (ModularForms_antitone k (level1_mono F Ideal.mul_le_left)))) hx))
    (iInf_mono fun φ ↦ Submodule.comap_mono <| Submodule.map_mono <| Submodule.comap_mono <|
      inf_le_inf_right _ (ModularFormsChar_le_mul k 𝔫 𝔮 ((Units.map φ.toMonoidHom).comp ψ)))

theorem stabilizeAt_mem_formsOverChar (P : PolarizationData F) {k : ℤ} {𝔫 𝔭 : (Ideal (𝓞 F))⁰}
    {A : Type*} [CommRing A] {ψ : NarrowRayClassGroup 𝔫 →* Aˣ} (β : A) {c : QExpansion F A}
    (hc : c ∈ formsOverChar P k 𝔫 A ψ) :
    stabilizeAt 𝔭 β c ∈
      formsOverChar P k (𝔫 * 𝔭) A (ψ.comp (classMap (narrowRayModulus_dvd_mul 𝔫 𝔭))) :=
  Submodule.sub_mem _ (formsOverChar_le_mul P k 𝔫 𝔭 A ψ hc)
    (Submodule.smul_mem _ β (levelRaiseQ_mem_formsOverChar P hc))

theorem stabilizeAt_mem_cuspFormsOverChar (P : PolarizationData F) {k : ℤ} {𝔫 𝔭 : (Ideal (𝓞 F))⁰}
    {A : Type*} [CommRing A] {ψ : NarrowRayClassGroup 𝔫 →* Aˣ} (β : A) {c : QExpansion F A}
    (hc : c ∈ cuspFormsOverChar P k 𝔫 A ψ) :
    stabilizeAt 𝔭 β c ∈
      cuspFormsOverChar P k (𝔫 * 𝔭) A (ψ.comp (classMap (narrowRayModulus_dvd_mul 𝔫 𝔭))) :=
  Submodule.sub_mem _ (cuspFormsOverChar_le_mul P k 𝔫 𝔭 A ψ hc)
    (Submodule.smul_mem _ β (levelRaiseQ_mem_cuspFormsOverChar P hc))

end TotallyReal

/-- Compatibility of `stabilizeAt` with Hida's ordinary projector `ordProjQ` at a single prime `𝔭`:
the unit-root stabilization is fixed by `e_𝔭`. -/
theorem ordProjQ_stabilizeAt_eq_self {A : Type*} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
    [IsAdicComplete I A] [Finite (A ⧸ I)] {k : ℤ} {𝔫 𝔭 : (Ideal (𝓞 F))⁰} (h𝔭 : 𝔭.1.IsPrime)
    (ψ : NarrowRayClassGroup 𝔫 →* Aˣ)
    {M : Submodule A (QExpansion F A)} [Module.Finite A M]
    (hM : ∀ x ∈ M, heckeQProd k (𝔫 * 𝔭) (ψ.comp (classMap (narrowRayModulus_dvd_mul 𝔫 𝔭)))
      {primePlace 𝔭 h𝔭} x ∈ M)
    {c : QExpansion F A} {α β : A} (hα : IsUnit α)
    (heig : heckeQ k 𝔫 ψ 𝔭 c = (α + β) • c)
    (hdet : α * β = charOnIdeal ψ 𝔭.1 * (Ideal.absNorm 𝔭.1 : A) ^ (k - 1).toNat)
    (hstab : stabilizeAt 𝔭 β c ∈ M) :
    ordProjQ I k (𝔫 * 𝔭) (ψ.comp (classMap (narrowRayModulus_dvd_mul 𝔫 𝔭)))
      {primePlace 𝔭 h𝔭} M hM ⟨stabilizeAt 𝔭 β c, hstab⟩ = ⟨stabilizeAt 𝔭 β c, hstab⟩ := by
  have : IsAdicComplete I M := isAdicComplete_of_finite I
  have hfinA : ∀ r : ℕ, Finite (A ⧸ I ^ r) := fun r ↦ by
    have := finite_quot_pow_smul_top (R := A) (M := A) I r
    have heq : (I ^ r • ⊤ : Submodule A A) = I ^ r := by simp [smul_eq_mul, Ideal.mul_top]
    exact heq ▸ this
  refine hidaProjector_of_eigenvalue_isUnit I (finite_quot_pow_smul_top I) hfinA hα ?_
  apply Subtype.ext
  simp only [LinearMap.restrict_apply, Submodule.coe_smul_of_tower, heckeQProd_singleton]
  exact heckeQ_stabilizeAt_eigenvalue k h𝔭 ψ heig hdet

/-- The non-unit-root stabilization (`β ∈ I`) is annihilated by `e_𝔭`. -/
theorem ordProjQ_stabilizeAt_nonunit_eq_zero {A : Type*} [CommRing A] [IsNoetherianRing A]
    (I : Ideal A) [IsAdicComplete I A] [Finite (A ⧸ I)] {k : ℤ} {𝔫 𝔭 : (Ideal (𝓞 F))⁰}
    (h𝔭 : 𝔭.1.IsPrime) (ψ : NarrowRayClassGroup 𝔫 →* Aˣ)
    {M : Submodule A (QExpansion F A)} [Module.Finite A M]
    (hM : ∀ x ∈ M, heckeQProd k (𝔫 * 𝔭) (ψ.comp (classMap (narrowRayModulus_dvd_mul 𝔫 𝔭)))
      {primePlace 𝔭 h𝔭} x ∈ M)
    {c : QExpansion F A} {α β : A} (hβ : β ∈ I)
    (heig : heckeQ k 𝔫 ψ 𝔭 c = (α + β) • c)
    (hdet : α * β = charOnIdeal ψ 𝔭.1 * (Ideal.absNorm 𝔭.1 : A) ^ (k - 1).toNat)
    (hstab : stabilizeAt 𝔭 α c ∈ M) :
    ordProjQ I k (𝔫 * 𝔭) (ψ.comp (classMap (narrowRayModulus_dvd_mul 𝔫 𝔭)))
      {primePlace 𝔭 h𝔭} M hM ⟨stabilizeAt 𝔭 α c, hstab⟩ = 0 := by
  have : IsAdicComplete I M := isAdicComplete_of_finite I
  refine hidaProjector_of_eigenvalue_mem I (finite_quot_pow_smul_top I) hβ ?_
  apply Subtype.ext
  simp only [LinearMap.restrict_apply, Submodule.coe_smul_of_tower, heckeQProd_singleton]
  exact heckeQ_stabilizeAt_eigenvalue k h𝔭 ψ (by rwa [add_comm]) (by rwa [mul_comm])

/-- **DK §8.4 eq. (L3352)**: `(α - β) • e_𝔭(c) = α • stabilizeAt 𝔭 β c` when `IsUnit α` and `β ∈ I`. -/
theorem ordProjQ_eq_smul_stabilizeAt {A : Type*} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
    [IsAdicComplete I A] [Finite (A ⧸ I)] {k : ℤ} {𝔫 𝔭 : (Ideal (𝓞 F))⁰} (h𝔭 : 𝔭.1.IsPrime)
    (ψ : NarrowRayClassGroup 𝔫 →* Aˣ)
    {M : Submodule A (QExpansion F A)} [Module.Finite A M]
    (hM : ∀ x ∈ M, heckeQProd k (𝔫 * 𝔭) (ψ.comp (classMap (narrowRayModulus_dvd_mul 𝔫 𝔭)))
      {primePlace 𝔭 h𝔭} x ∈ M)
    {c : QExpansion F A} {α β : A} (hα : IsUnit α) (hβ : β ∈ I)
    (heig : heckeQ k 𝔫 ψ 𝔭 c = (α + β) • c)
    (hdet : α * β = charOnIdeal ψ 𝔭.1 * (Ideal.absNorm 𝔭.1 : A) ^ (k - 1).toNat)
    (hc : c ∈ M) (hlr : levelRaiseQ 𝔭 c ∈ M) :
    (α - β) • (ordProjQ I k (𝔫 * 𝔭) (ψ.comp (classMap (narrowRayModulus_dvd_mul 𝔫 𝔭)))
      {primePlace 𝔭 h𝔭} M hM ⟨c, hc⟩).1 = α • stabilizeAt 𝔭 β c := by
  let ψ' := ψ.comp (classMap (narrowRayModulus_dvd_mul 𝔫 𝔭))
  have hstab1 : stabilizeAt 𝔭 β c ∈ M := Submodule.sub_mem _ hc (Submodule.smul_mem _ β hlr)
  have hstab2 : stabilizeAt 𝔭 α c ∈ M := Submodule.sub_mem _ hc (Submodule.smul_mem _ α hlr)
  have hlin : (α - β) • (⟨c, hc⟩ : M) =
      α • (⟨stabilizeAt 𝔭 β c, hstab1⟩ : M) - β • (⟨stabilizeAt 𝔭 α c, hstab2⟩ : M) := by
    apply Subtype.ext
    simp only [Submodule.coe_sub, Submodule.coe_smul_of_tower, stabilizeAt_apply, sub_smul,
      smul_sub, smul_comm α β]
    abel
  have hproj := congrArg (ordProjQ I k (𝔫 * 𝔭) ψ' {primePlace 𝔭 h𝔭} M hM) hlin
  simp only [map_smul, map_sub] at hproj
  rw [ordProjQ_stabilizeAt_eq_self I h𝔭 ψ hM hα heig hdet hstab1,
    ordProjQ_stabilizeAt_nonunit_eq_zero I h𝔭 ψ hM hβ heig hdet hstab2, smul_zero, sub_zero] at hproj
  exact congrArg Subtype.val hproj

/-- **DK §8.4 eq. (L3360)**: `e_𝔭 ((U_𝔭 - α) c) = 0` when `β ∈ I`. -/
theorem ordProjQ_sub_smul_eq_zero {A : Type*} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
    [IsAdicComplete I A] [Finite (A ⧸ I)] {k : ℤ} {𝔫 𝔭 : (Ideal (𝓞 F))⁰} (h𝔭 : 𝔭.1.IsPrime)
    (ψ : NarrowRayClassGroup 𝔫 →* Aˣ)
    {M : Submodule A (QExpansion F A)} [Module.Finite A M]
    (hM : ∀ x ∈ M, heckeQProd k (𝔫 * 𝔭) (ψ.comp (classMap (narrowRayModulus_dvd_mul 𝔫 𝔭)))
      {primePlace 𝔭 h𝔭} x ∈ M)
    {c : QExpansion F A} {α β : A} (hβ : β ∈ I)
    (heig : heckeQ k 𝔫 ψ 𝔭 c = (α + β) • c)
    (hdet : α * β = charOnIdeal ψ 𝔭.1 * (Ideal.absNorm 𝔭.1 : A) ^ (k - 1).toNat)
    (hsub : heckeQ k (𝔫 * 𝔭) (ψ.comp (classMap (narrowRayModulus_dvd_mul 𝔫 𝔭))) 𝔭 c - α • c ∈ M)
    (hstab : stabilizeAt 𝔭 α c ∈ M) :
    ordProjQ I k (𝔫 * 𝔭) (ψ.comp (classMap (narrowRayModulus_dvd_mul 𝔫 𝔭)))
      {primePlace 𝔭 h𝔭} M hM ⟨_, hsub⟩ = 0 := by
  have heq : (⟨_, hsub⟩ : M) = β • (⟨stabilizeAt 𝔭 α c, hstab⟩ : M) :=
    Subtype.ext (heckeQ_sub_smul_eq_smul_stabilizeAt k h𝔭 ψ heig hdet)
  rw [heq, map_smul, ordProjQ_stabilizeAt_nonunit_eq_zero I h𝔭 ψ hM hβ heig hdet hstab, smul_zero]

/-- **DK §8.4 eq. (L3368)**: `e_𝔭 ((U_𝔭 - α) c) = β • stabilizeAt 𝔭 α c` when `IsUnit β`. -/
theorem ordProjQ_sub_smul_of_isUnit {A : Type*} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
    [IsAdicComplete I A] [Finite (A ⧸ I)] {k : ℤ} {𝔫 𝔭 : (Ideal (𝓞 F))⁰} (h𝔭 : 𝔭.1.IsPrime)
    (ψ : NarrowRayClassGroup 𝔫 →* Aˣ)
    {M : Submodule A (QExpansion F A)} [Module.Finite A M]
    (hM : ∀ x ∈ M, heckeQProd k (𝔫 * 𝔭) (ψ.comp (classMap (narrowRayModulus_dvd_mul 𝔫 𝔭)))
      {primePlace 𝔭 h𝔭} x ∈ M)
    {c : QExpansion F A} {α β : A} (hβ : IsUnit β)
    (heig : heckeQ k 𝔫 ψ 𝔭 c = (α + β) • c)
    (hdet : α * β = charOnIdeal ψ 𝔭.1 * (Ideal.absNorm 𝔭.1 : A) ^ (k - 1).toNat)
    (hsub : heckeQ k (𝔫 * 𝔭) (ψ.comp (classMap (narrowRayModulus_dvd_mul 𝔫 𝔭))) 𝔭 c - α • c ∈ M)
    (hstab : stabilizeAt 𝔭 α c ∈ M) :
    (ordProjQ I k (𝔫 * 𝔭) (ψ.comp (classMap (narrowRayModulus_dvd_mul 𝔫 𝔭)))
      {primePlace 𝔭 h𝔭} M hM ⟨_, hsub⟩).1 = β • stabilizeAt 𝔭 α c := by
  have heq : (⟨_, hsub⟩ : M) = β • (⟨stabilizeAt 𝔭 α c, hstab⟩ : M) :=
    Subtype.ext (heckeQ_sub_smul_eq_smul_stabilizeAt k h𝔭 ψ heig hdet)
  rw [heq, map_smul, ordProjQ_stabilizeAt_eq_self I h𝔭 ψ hM hβ
    (by rwa [add_comm]) (by rwa [mul_comm]) hstab]
  rfl

end Lib.HilbertModularForms
