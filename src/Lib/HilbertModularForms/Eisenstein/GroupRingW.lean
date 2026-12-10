module

public import Lib.HilbertModularForms.Analytic.GroupRing
public import Lib.HilbertModularForms.Eisenstein.ModifiedW
import Lib.HilbertModularForms.Eisenstein.WkHecke
import Mathlib.Tactic.TypeStar

/-!
# Group-ring valued modified Eisenstein series `W_k` (Dasgupta–Kakde 2023, Proposition 8.14)

Defines the group-ring valued modified Eisenstein series `groupRingW` in `QExpansion F A` via
`Classical.epsilon` and establishes:

* `Lib.HilbertModularForms.IntegralLatticeFull`: explicit Shimura rationality hypothesis
  `qExpImage ≤ formsOver … ℂ`.
* `Lib.HilbertModularForms.HasGroupRingW`, `Lib.HilbertModularForms.groupRingW`: existence
  predicate and canonical `QExpansion F A` realization.
* `Lib.HilbertModularForms.groupRingW_mem`, `Lib.HilbertModularForms.groupRingW_coeff`,
  `Lib.HilbertModularForms.groupRingW_unique`, `Lib.HilbertModularForms.groupRingW_map`.
* `Lib.HilbertModularForms.hasGroupRingW_of_specializations` (Dasgupta–Kakde 2023, Prop. 8.14 via
  `formsOverChar_of_specializations`) and `Lib.HilbertModularForms.hasGroupRingW_complex_of_eisenstein`.
* Transferred normalization, `T_𝔩`/`U_𝔭` Hecke eigen-identities, and weight-`1` congruences on
  `(groupRingW …).coeff`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain NumberField TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Explicit Shimura rationality hypothesis (Contract `#7(a1)`, `g0_g_hmf_design.md §3`):
every complex modular form's `q`-expansion lies in the `ℂ`-span of integral `q`-expansions. -/
def IntegralLatticeFull (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) : Prop :=
  qExpImage P k (ModularForms k (K1 𝔫)) ≤ formsOver P k (K1 𝔫) ℂ

/-- Existence predicate for the group-ring modified Eisenstein series `W_k` over `A`. -/
def HasGroupRingW (P : PolarizationData F) (k : ℤ) (𝔠 : (Ideal (𝓞 F))⁰)
    (T P_dep : Finset (HeightOneSpectrum (𝓞 F))) (A : Type*) [CommRing A]
    (ψ : NarrowRayClassGroup 𝔠 →* Aˣ) (v : WkVariant) : Prop :=
  ∃ c ∈ formsOverChar P k (wkLevel 𝔠 T P_dep v) A (wkChar 𝔠 T P_dep v ψ),
    c.coeff = wkCoeff k 𝔠 T P_dep ψ v

/-- The group-ring modified Eisenstein series `W_k` in `QExpansion F A`, defined via
`Classical.epsilon` on `formsOverChar` and its non-constant `q`-expansion `wkCoeff`
(DK Prop 8.14, G0-G Decisions H3 & H5). -/
def groupRingW (P : PolarizationData F) (k : ℤ) (𝔠 : (Ideal (𝓞 F))⁰)
    (T P_dep : Finset (HeightOneSpectrum (𝓞 F))) (A : Type*) [CommRing A]
    (ψ : NarrowRayClassGroup 𝔠 →* Aˣ) (v : WkVariant) : QExpansion F A :=
  Classical.epsilon fun c : QExpansion F A ↦
    c ∈ formsOverChar P k (wkLevel 𝔠 T P_dep v) A (wkChar 𝔠 T P_dep v ψ) ∧
      c.coeff = wkCoeff k 𝔠 T P_dep ψ v

/-! ### Specification, uniqueness, and base-change functoriality -/

theorem groupRingW_mem (P : PolarizationData F) (k : ℤ) (𝔠 : (Ideal (𝓞 F))⁰)
    (T P_dep : Finset (HeightOneSpectrum (𝓞 F))) {A : Type*} [CommRing A]
    (ψ : NarrowRayClassGroup 𝔠 →* Aˣ) (v : WkVariant)
    (h : HasGroupRingW P k 𝔠 T P_dep A ψ v) :
    groupRingW P k 𝔠 T P_dep A ψ v ∈
      formsOverChar P k (wkLevel 𝔠 T P_dep v) A (wkChar 𝔠 T P_dep v ψ) :=
  (Classical.epsilon_spec h).1

theorem groupRingW_coeff (P : PolarizationData F) (k : ℤ) (𝔠 : (Ideal (𝓞 F))⁰)
    (T P_dep : Finset (HeightOneSpectrum (𝓞 F))) {A : Type*} [CommRing A]
    (ψ : NarrowRayClassGroup 𝔠 →* Aˣ) (v : WkVariant)
    (h : HasGroupRingW P k 𝔠 T P_dep A ψ v) :
    (groupRingW P k 𝔠 T P_dep A ψ v).coeff = wkCoeff k 𝔠 T P_dep ψ v :=
  (Classical.epsilon_spec h).2

/-- Uniqueness of `groupRingW` for `k ≠ 0` when `ℂ`-points of `A` are jointly injective. -/
theorem groupRingW_unique (P : PolarizationData F) {k : ℤ} (hk : k ≠ 0) (𝔠 : (Ideal (𝓞 F))⁰)
    (T P_dep : Finset (HeightOneSpectrum (𝓞 F))) {A : Type*} [CommRing A]
    (hinj : ∀ a : A, (∀ φ : A →+* ℂ, φ a = 0) → a = 0)
    (ψ : NarrowRayClassGroup 𝔠 →* Aˣ) (v : WkVariant) {c : QExpansion F A}
    (hc_mem : c ∈ formsOverChar P k (wkLevel 𝔠 T P_dep v) A (wkChar 𝔠 T P_dep v ψ))
    (hc_coeff : c.coeff = wkCoeff k 𝔠 T P_dep ψ v) :
    c = groupRingW P k 𝔠 T P_dep A ψ v := by
  have hex : HasGroupRingW P k 𝔠 T P_dep A ψ v := ⟨c, hc_mem, hc_coeff⟩
  have hg_mem := groupRingW_mem P k 𝔠 T P_dep ψ v hex
  have hg_coeff := groupRingW_coeff P k 𝔠 T P_dep ψ v hex
  have hφ_eq : ∀ φ : A →+* ℂ, QExpansion.map φ c = QExpansion.map φ (groupRingW P k 𝔠 T P_dep A ψ v) := by
    intro φ
    have h1 := ((mem_formsOverChar_iff P k (wkLevel 𝔠 T P_dep v)).mp hc_mem).2 φ
    have h2 := ((mem_formsOverChar_iff P k (wkLevel 𝔠 T P_dep v)).mp hg_mem).2 φ
    rw [mem_qExpImage_iff P k (ModularFormsChar_le k _ _ |>.trans (ModularForms_le_holomorphic k _))] at h1 h2
    obtain ⟨f₁, hf₁, hq₁⟩ := h1
    obtain ⟨f₂, hf₂, hq₂⟩ := h2
    rw [← hq₁, ← hq₂]
    refine qExp_eq_of_coeff_eq P hk (wkLevel 𝔠 T P_dep v) (ModularFormsChar_le k _ _ hf₁)
      (ModularFormsChar_le k _ _ hf₂) ?_
    ext 𝔪
    rw [hq₁, hq₂]
    simp [hc_coeff, hg_coeff]
  ext 𝔪
  · exact congrFun (hc_coeff.trans hg_coeff.symm) 𝔪
  · apply sub_eq_zero.mp
    refine hinj _ fun φ ↦ ?_
    rw [map_sub, sub_eq_zero]
    exact congrFun (congrArg Prod.snd (hφ_eq φ)) 𝔪

omit [NumberField.IsTotallyReal F] in
/-- Base-change functoriality of `wkChar`. -/
theorem wkChar_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (𝔠 : (Ideal (𝓞 F))⁰) (T P_dep : Finset (HeightOneSpectrum (𝓞 F))) (v : WkVariant)
    (ψ : NarrowRayClassGroup 𝔠 →* Aˣ) :
    (Units.map φ.toMonoidHom).comp (wkChar 𝔠 T P_dep v ψ) =
      wkChar 𝔠 T P_dep v ((Units.map φ.toMonoidHom).comp ψ) := by
  ext x; rfl

/-- Base-change functoriality of `groupRingW` along any ring homomorphism `φ : A →+* B`. -/
theorem groupRingW_map (P : PolarizationData F) {k : ℤ} (hk : k ≠ 0) (𝔠 : (Ideal (𝓞 F))⁰)
    (T P_dep : Finset (HeightOneSpectrum (𝓞 F))) {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (hinjB : ∀ b : B, (∀ τ : B →+* ℂ, τ b = 0) → b = 0)
    (ψ : NarrowRayClassGroup 𝔠 →* Aˣ) (v : WkVariant)
    (hA : HasGroupRingW P k 𝔠 T P_dep A ψ v) :
    QExpansion.map φ (groupRingW P k 𝔠 T P_dep A ψ v) =
      groupRingW P k 𝔠 T P_dep B ((Units.map φ.toMonoidHom).comp ψ) v := by
  refine groupRingW_unique P hk 𝔠 T P_dep hinjB ((Units.map φ.toMonoidHom).comp ψ) v ?_ ?_
  · rw [← wkChar_map]
    exact map_mem_formsOverChar P k (wkLevel 𝔠 T P_dep v) φ (groupRingW_mem P k 𝔠 T P_dep ψ v hA)
  · ext 𝔪
    simp [groupRingW_coeff P k 𝔠 T P_dep ψ v hA, wkCoeff_map]

/-! ### Existence theorems (DK Proposition 8.14) -/

/-- DK Proposition 8.14 via specializations (`GroupRing.formsOverChar_of_specializations`):
under finite rank of `integralQExp`, a `q`-expansion over `A` with non-constant coefficients
`wkCoeff` whose `O`-specializations belong to `formsOverChar` witnesses `HasGroupRingW`. -/
theorem hasGroupRingW_of_specializations (P : PolarizationData F) (k : ℤ) (𝔠 : (Ideal (𝓞 F))⁰)
    (T P_dep : Finset (HeightOneSpectrum (𝓞 F))) (v : WkVariant)
    [Module.Finite ℤ (integralQExp P k (K1 (wkLevel 𝔠 T P_dep v)))]
    {A O J : Type*} [CommRing A] [CommRing O] [Finite J]
    (ι : A →+* (J → O)) (hι : Function.Injective ι)
    (hfac : ∀ φ : A →+* ℂ, ∃ (j : J) (φ' : O →+* ℂ),
      φ = φ'.comp ((Pi.evalRingHom (fun _ : J ↦ O) j).comp ι))
    (ψ : NarrowRayClassGroup 𝔠 →* Aˣ) (c : QExpansion F A)
    (hc : c.coeff = wkCoeff k 𝔠 T P_dep ψ v)
    (hO : ∀ j : J,
      QExpansion.map ((Pi.evalRingHom (fun _ : J ↦ O) j).comp ι) c ∈
        formsOverChar P k (wkLevel 𝔠 T P_dep v) O
          ((Units.map ((Pi.evalRingHom (fun _ : J ↦ O) j).comp ι).toMonoidHom).comp
            (wkChar 𝔠 T P_dep v ψ))) :
    HasGroupRingW P k 𝔠 T P_dep A ψ v :=
  ⟨c, formsOverChar_of_specializations P k (wkLevel 𝔠 T P_dep v) ι hι hfac
    (wkChar 𝔠 T P_dep v ψ) c hO, hc⟩

/-- Complex existence of `groupRingW` from `IntegralLatticeFull` and `HasEisensteinVariant` for all
`Aut(ℂ)`-twists of `ψ`. -/
theorem hasGroupRingW_complex_of_eisenstein (P : PolarizationData F) (k : ℤ) (𝔠 : (Ideal (𝓞 F))⁰)
    (T P_dep : Finset (HeightOneSpectrum (𝓞 F))) (ψ : NarrowRayClassGroup 𝔠 →* ℂˣ)
    (v : WkVariant) (hFull : IntegralLatticeFull P k (wkLevel 𝔠 T P_dep v))
    (hEis : ∀ φ : ℂ →+* ℂ, HasEisensteinVariant P k 𝔠 P_dep ((Units.map φ.toMonoidHom).comp ψ) v)
    (hconst : ∀ (φ : ℂ →+* ℂ) (cl : NarrowClassGroup F),
      φ ((qExp P k (analyticWk P k 𝔠 T P_dep ψ v)).const cl) =
        (qExp P k (analyticWk P k 𝔠 T P_dep ((Units.map φ.toMonoidHom).comp ψ) v)).const cl) :
    HasGroupRingW P k 𝔠 T P_dep ℂ ψ v := by
  let c := qExp P k (analyticWk P k 𝔠 T P_dep ψ v)
  have hψid : (Units.map (RingHom.id ℂ).toMonoidHom).comp ψ = ψ := by ext x; rfl
  have h1 : HasEisensteinVariant P k 𝔠 P_dep ψ v := hψid ▸ hEis (RingHom.id ℂ)
  refine ⟨c, (mem_formsOverChar_iff P k (wkLevel 𝔠 T P_dep v)).mpr ⟨?_, fun φ ↦ ?_⟩,
    qExp_coeff_analyticWk P k 𝔠 T P_dep ψ v h1⟩
  · refine hFull ((mem_qExpImage_iff P k (ModularForms_le_holomorphic k _)).mpr ?_)
    exact ⟨analyticWk P k 𝔠 T P_dep ψ v,
      ModularFormsChar_le k _ _ (analyticWk_mem_char P k 𝔠 T P_dep ψ v h1), rfl⟩
  · rw [wkChar_map,
      mem_qExpImage_iff P k (ModularFormsChar_le k _ _ |>.trans (ModularForms_le_holomorphic k _))]
    refine ⟨analyticWk P k 𝔠 T P_dep ((Units.map φ.toMonoidHom).comp ψ) v,
      analyticWk_mem_char P k 𝔠 T P_dep _ v (hEis φ), ?_⟩
    ext 𝔪
    · change (qExp P k (analyticWk P k 𝔠 T P_dep ((Units.map φ.toMonoidHom).comp ψ) v)).coeff 𝔪 =
        φ (c.coeff 𝔪)
      rw [qExp_coeff_analyticWk P k 𝔠 T P_dep _ v (hEis φ),
        show c.coeff 𝔪 = wkCoeff k 𝔠 T P_dep ψ v 𝔪 from
          congrFun (qExp_coeff_analyticWk P k 𝔠 T P_dep ψ v h1) 𝔪,
        wkCoeff_map]
    · exact (hconst φ 𝔪).symm

/-! ### Transferred `WkCoeff` and `WkHecke` corollaries on `groupRingW` -/

theorem groupRingW_coeff_one (P : PolarizationData F) (k : ℤ) (𝔠 : (Ideal (𝓞 F))⁰)
    (T P_dep : Finset (HeightOneSpectrum (𝓞 F))) {A : Type*} [CommRing A]
    (ψ : NarrowRayClassGroup 𝔠 →* Aˣ) (v : WkVariant)
    (h : HasGroupRingW P k 𝔠 T P_dep A ψ v) :
    (groupRingW P k 𝔠 T P_dep A ψ v).coeff 1 = 1 := by
  rw [groupRingW_coeff P k 𝔠 T P_dep ψ v h, wkCoeff_one]

theorem heckeQ_groupRingW_good (P : PolarizationData F) (k : ℤ) (𝔠 𝔫' : (Ideal (𝓞 F))⁰)
    (T P_dep : Finset (HeightOneSpectrum (𝓞 F))) {A : Type*} [CommRing A]
    (ψ : NarrowRayClassGroup 𝔠 →* Aˣ) (ψ' : NarrowRayClassGroup 𝔫' →* Aˣ)
    {v : WkVariant} (hv : v ≠ .dual) (h : HasGroupRingW P k 𝔠 T P_dep A ψ v)
    {𝔩 : (Ideal (𝓞 F))⁰} (h𝔩 : 𝔩.1.IsPrime)
    (hT : ∀ w ∈ T, w.asIdeal ≠ 𝔩.1) (hP : ∀ w ∈ P_dep, w.asIdeal ≠ 𝔩.1)
    (hψ : charOnIdeal ψ' 𝔩.1 = charOnIdeal ψ 𝔩.1) (𝔪 : (Ideal (𝓞 F))⁰) :
    (heckeQ k 𝔫' ψ' 𝔩 (groupRingW P k 𝔠 T P_dep A ψ v)).coeff 𝔪 =
      (charOnIdeal ψ 𝔩.1 + (Ideal.absNorm 𝔩.1 : A) ^ (k - 1).toNat) *
        (groupRingW P k 𝔠 T P_dep A ψ v).coeff 𝔪 :=
  heckeQ_wkCoeff_good k 𝔠 𝔫' T P_dep ψ ψ' hv h𝔩 hT hP hψ
    (groupRingW_coeff P k 𝔠 T P_dep ψ v h) 𝔪

theorem heckeQ_groupRingW_U_one (P : PolarizationData F) (k : ℤ) (𝔠 𝔫' : (Ideal (𝓞 F))⁰)
    (T P_dep : Finset (HeightOneSpectrum (𝓞 F))) {A : Type*} [CommRing A]
    (ψ : NarrowRayClassGroup 𝔠 →* Aˣ) (ψ' : NarrowRayClassGroup 𝔫' →* Aˣ)
    (h : HasGroupRingW P k 𝔠 T P_dep A ψ .one)
    {𝔭 : HeightOneSpectrum (𝓞 F)} (h𝔭𝔠 : 𝔭.asIdeal ∣ 𝔠.1) (h𝔭𝔫 : 𝔭.asIdeal ∣ 𝔫'.1)
    (hT : 𝔭 ∉ T) (𝔪 : (Ideal (𝓞 F))⁰) :
    (heckeQ k 𝔫' ψ' (primeIdeal0 𝔭) (groupRingW P k 𝔠 T P_dep A ψ .one)).coeff 𝔪 =
      (Ideal.absNorm 𝔭.asIdeal : A) ^ (k - 1).toNat *
        (groupRingW P k 𝔠 T P_dep A ψ .one).coeff 𝔪 :=
  heckeQ_wkCoeff_U_one k 𝔠 𝔫' T P_dep ψ ψ' h𝔭𝔠 h𝔭𝔫 hT
    (groupRingW_coeff P k 𝔠 T P_dep ψ .one h) 𝔪

theorem heckeQ_groupRingW_U_oneP (P : PolarizationData F) (k : ℤ) (𝔠 𝔫' : (Ideal (𝓞 F))⁰)
    (T P_dep : Finset (HeightOneSpectrum (𝓞 F))) {A : Type*} [CommRing A]
    (ψ : NarrowRayClassGroup 𝔠 →* Aˣ) (ψ' : NarrowRayClassGroup 𝔫' →* Aˣ)
    (h : HasGroupRingW P k 𝔠 T P_dep A ψ .oneP)
    {𝔭 : HeightOneSpectrum (𝓞 F)} (h𝔭P : 𝔭 ∈ P_dep) (h𝔭𝔫 : 𝔭.asIdeal ∣ 𝔫'.1) (hT : 𝔭 ∉ T)
    (𝔪 : (Ideal (𝓞 F))⁰) :
    (heckeQ k 𝔫' ψ' (primeIdeal0 𝔭) (groupRingW P k 𝔠 T P_dep A ψ .oneP)).coeff 𝔪 =
      charOnIdeal ψ 𝔭.asIdeal * (groupRingW P k 𝔠 T P_dep A ψ .oneP).coeff 𝔪 :=
  heckeQ_wkCoeff_U_oneP k 𝔠 𝔫' T P_dep ψ ψ' h𝔭P h𝔭𝔫 hT
    (groupRingW_coeff P k 𝔠 T P_dep ψ .oneP h) 𝔪

theorem heckeQ_groupRingW_U_psiP (P : PolarizationData F) (k : ℤ) (𝔠 𝔫' : (Ideal (𝓞 F))⁰)
    (T P_dep : Finset (HeightOneSpectrum (𝓞 F))) {A : Type*} [CommRing A]
    (ψ : NarrowRayClassGroup 𝔠 →* Aˣ) (ψ' : NarrowRayClassGroup 𝔫' →* Aˣ)
    (h : HasGroupRingW P k 𝔠 T P_dep A ψ .psiP)
    {𝔭 : HeightOneSpectrum (𝓞 F)} (h𝔭 : 𝔭.asIdeal ∣ 𝔠.1 ∨ 𝔭 ∈ P_dep) (h𝔭𝔫 : 𝔭.asIdeal ∣ 𝔫'.1)
    (hT : 𝔭 ∉ T) (𝔪 : (Ideal (𝓞 F))⁰) :
    (heckeQ k 𝔫' ψ' (primeIdeal0 𝔭) (groupRingW P k 𝔠 T P_dep A ψ .psiP)).coeff 𝔪 =
      (Ideal.absNorm 𝔭.asIdeal : A) ^ (k - 1).toNat *
        (groupRingW P k 𝔠 T P_dep A ψ .psiP).coeff 𝔪 :=
  heckeQ_wkCoeff_U_psiP k 𝔠 𝔫' T P_dep ψ ψ' h𝔭 h𝔭𝔫 hT
    (groupRingW_coeff P k 𝔠 T P_dep ψ .psiP h) 𝔪

theorem groupRingW_oneP_coeffModEq_weight_one (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {p N : ℕ} [Fact p.Prime] (hdvd : Nat.totient (p ^ N) ∣ (k - 1).toNat)
    (𝔠 : (Ideal (𝓞 F))⁰) (T P_dep : Finset (HeightOneSpectrum (𝓞 F)))
    (hT : ∀ v ∈ T, Nat.Coprime (Ideal.absNorm v.asIdeal) p)
    (hP : ∀ w : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ w.asIdeal → w ∈ P_dep)
    {A : Type*} [CommRing A] (ψ : NarrowRayClassGroup 𝔠 →* Aˣ)
    (hkW : HasGroupRingW P k 𝔠 T P_dep A ψ .oneP)
    (h1W : HasGroupRingW P 1 𝔠 T P_dep A ψ .oneP) :
    QExpansion.CoeffModEq (Ideal.span {(p ^ N : A)})
      (groupRingW P k 𝔠 T P_dep A ψ .oneP) (groupRingW P 1 𝔠 T P_dep A ψ .oneP) := by
  intro 𝔪
  rw [groupRingW_coeff P k 𝔠 T P_dep ψ .oneP hkW, groupRingW_coeff P 1 𝔠 T P_dep ψ .oneP h1W]
  exact wkCoeff_oneP_modEq_weight_one hk hdvd 𝔠 T P_dep hT hP ψ 𝔪

end Lib.HilbertModularForms
