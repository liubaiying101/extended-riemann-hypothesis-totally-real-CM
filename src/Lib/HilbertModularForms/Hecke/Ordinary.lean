module

public import Lib.HilbertModularForms.Analytic.GroupRing
public import Lib.HilbertModularForms.Analytic.HeckeQExp
public import Lib.HilbertModularForms.Hecke.Commutative
public import Lib.HilbertModularForms.Hecke.HidaProjector
import Lib.HilbertModularForms.Hecke.GroupRingHecke
import Lib.HilbertModularForms.Hecke.QExpCompat
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.Tactic.TypeStar

/-!
# Concrete ordinary projection `ordProjQ` on group-ring Hilbert modular forms

Applies the abstract algebraic `hidaProjector` (`HidaProjector.lean`) to finite modules over
Noetherian `I`-adically complete rings with finite residue ring (`isAdicComplete_of_finite`,
`finite_quot_pow_smul_top`), and specializes to:
* `heckeQProd`: product `U_S = ∏_{𝔭 ∈ S} heckeQ k 𝔫 ψ 𝔭` on `QExpansion F A`.
* `ordProjQ`: Hida's ordinary projector on any finite `heckeQProd`-stable submodule
  `M ≤ QExpansion F A` (assuming `[Module.Finite A M]`).
* `ordProjForms`, `ordProjCuspForms`, `ordFormsOverChar`, `ordCuspFormsOverChar`.
* `ordProjCuspForms_coe_eq` and `ordProjQ_coeffModEq` (Dasgupta–Kakde 2023, Remark 8.20).
-/

@[expose] public section

noncomputable section

open IsDedekindDomain NumberField Submodule
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

/-! ### Completeness and finite quotients for finite modules over complete Noetherian rings -/

/-- Any finitely generated module over an `I`-adically complete Noetherian ring is `I`-adically
complete. -/
theorem isAdicComplete_of_finite {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (I : Ideal R) [IsNoetherianRing R] [IsAdicComplete I R] [Module.Finite R M] :
    IsAdicComplete I M := by
  have hhaus : IsHausdorff I M := IsHausdorff.of_le_jacobson I M (IsAdicComplete.le_jacobson I)
  have hprec : IsPrecomplete I M := ⟨fun x hx ↦ by
    obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
    have hsurj_pow : ∀ k : ℕ, ∀ y ∈ (I ^ k • ⊤ : Submodule R M),
        ∃ d ∈ (I ^ k • ⊤ : Submodule R (Fin n → R)), f d = y := fun k y hy ↦ by
      have hmap : Submodule.map f (I ^ k • ⊤ : Submodule R (Fin n → R)) =
          (I ^ k • ⊤ : Submodule R M) := by
        rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hf]
      exact Submodule.mem_map.mp (hmap.symm ▸ hy)
    let lift0 : Fin n → R := (hf (x 0)).choose
    let step : ∀ k : ℕ, { d : Fin n → R // d ∈ (I ^ k • ⊤ : Submodule R (Fin n → R)) ∧
        f d = x (k + 1) - x k } := fun k ↦
      let hdiff : x (k + 1) - x k ∈ (I ^ k • ⊤ : Submodule R M) := by
        simpa [SModEq.sub_mem] using (hx (Nat.le_succ k)).symm
      ⟨(hsurj_pow k _ hdiff).choose, (hsurj_pow k _ hdiff).choose_spec⟩
    let y : ℕ → Fin n → R := fun m ↦ lift0 + ∑ k ∈ Finset.range m, (step k).1
    have hfy : ∀ m : ℕ, f (y m) = x m := fun m ↦ by
      induction m with
      | zero => simpa [y] using (hf (x 0)).choose_spec
      | succ m ih =>
        simp only [y, Finset.sum_range_succ, ← add_assoc, map_add]
        rw [← map_add]; change f (y m) + f (step m).1 = x (m + 1); rw [ih, (step m).2.2]; abel
    have hy_cauchy : ∀ (i : Fin n) {a b : ℕ}, a ≤ b →
        y a i ≡ y b i [SMOD (I ^ a • ⊤ : Submodule R R)] := fun i {a b} hab ↦ by
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
      have hsub : y a i - y b i = - ∑ k ∈ Finset.Ico a b, (step k).1 i := by
        simp only [y, Pi.add_apply, Finset.sum_apply]; rw [← Finset.sum_range_add_sum_Ico _ hab]; ring
      rw [hsub, Ideal.neg_mem_iff]
      refine Submodule.sum_mem _ fun k hk ↦ ?_
      have hle : (I ^ k • ⊤ : Submodule R (Fin n → R)) ≤ (I ^ a • ⊤ : Submodule R (Fin n → R)) :=
        Submodule.smul_mono_left (Ideal.pow_le_pow_right (Finset.mem_Ico.mp hk).1)
      have h1 := Submodule.mem_map_of_mem (f := LinearMap.proj i) (hle (step k).2.1)
      rw [Submodule.map_smul'', Submodule.map_top] at h1
      simpa [smul_eq_mul, Ideal.mul_top] using Submodule.smul_mono le_rfl le_top h1
    choose L hL using fun i : Fin n ↦ IsPrecomplete.prec (I := I) (M := R) inferInstance (hy_cauchy i)
    refine ⟨f L, fun m ↦ ?_⟩
    rw [← hfy m, SModEq.sub_mem, ← map_sub]
    have hmemL : y m - L ∈ (I ^ m • ⊤ : Submodule R (Fin n → R)) := by
      rw [show y m - L = ∑ i : Fin n, (y m i - L i) • Pi.single i (1 : R) by
        ext j; simp [Finset.sum_apply, Pi.single_apply]]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem_smul ?_ trivial
      simpa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] using hL i m
    have hmap : Submodule.map f (I ^ m • ⊤ : Submodule R (Fin n → R)) =
        (I ^ m • ⊤ : Submodule R M) := by
      rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hf]
    exact hmap ▸ Submodule.mem_map_of_mem hmemL⟩
  exact ⟨⟩

/-- For a Noetherian ring `R` with finite quotient `R ⧸ I`, any finite `R`-module `M` has finite
quotients `M ⧸ (I ^ r • ⊤)` for all `r : ℕ`. -/
theorem finite_quot_pow_smul_top {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (I : Ideal R) [IsNoetherianRing R] [Finite (R ⧸ I)] [Module.Finite R M] :
    ∀ r : ℕ, Finite (M ⧸ (I ^ r • ⊤ : Submodule R M))
  | 0 => by
    have : Subsingleton (M ⧸ (I ^ 0 • ⊤ : Submodule R M)) := by simp [pow_zero, Ideal.one_eq_top]
    infer_instance
  | r + 1 => by
    classical
    have : Finite (M ⧸ (I ^ r • ⊤ : Submodule R M)) := finite_quot_pow_smul_top I r
    let P := (I ^ r • ⊤ : Submodule R M)
    let Q := (I ^ (r + 1) • ⊤ : Submodule R M)
    have hQP : Q ≤ P := Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ r))
    let π : (M ⧸ Q) →ₗ[R] (M ⧸ P) := Submodule.factor hQP
    have hker : Finite (LinearMap.ker π) := by
      obtain ⟨s, hs⟩ := IsNoetherian.noetherian P
      let e : (s → R ⧸ I) → M ⧸ Q := fun c ↦ ∑ x : s, Quotient.out (c x) • Q.mkQ x.1
      have hsurj : ∀ y ∈ LinearMap.ker π, ∃ c : s → R ⧸ I, e c = y := fun y hy ↦ by
        obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective Q y
        have hmP : m ∈ P := by simpa [π, LinearMap.mem_ker, Submodule.Quotient.mk_eq_zero] using hy
        rw [← hs, Submodule.mem_span_finset] at hmP
        obtain ⟨a, _, ha⟩ := hmP
        refine ⟨fun x ↦ Ideal.Quotient.mk I (a x.1), ?_⟩
        simp only [e]
        rw [show Q.mkQ m = ∑ x : s, a x.1 • Q.mkQ x.1 by
          rw [← ha, ← Finset.sum_attach s (fun z ↦ a z • z), map_sum]
          exact Finset.sum_congr rfl fun x _ ↦ map_smul _ _ _]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← sub_eq_zero, ← sub_smul, ← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        have hdiff : Quotient.out (Ideal.Quotient.mk I (a x.1)) - a x.1 ∈ I := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, Ideal.Quotient.mk_out, sub_self]
        have hxP : x.1 ∈ P := hs ▸ Submodule.subset_span x.2
        simpa [P, Q, pow_succ', mul_smul] using Submodule.smul_mem_smul hdiff hxP
      have : Finite (s → R ⧸ I) := Pi.finite
      exact Finite.of_surjective
        (fun c : s → R ⧸ I ↦ if h : e c ∈ LinearMap.ker π then ⟨e c, h⟩ else 0)
        (fun ⟨y, hy⟩ ↦ by obtain ⟨c, hc⟩ := hsurj y hy; exact ⟨c, by simp [hc, hy]⟩)
    let g : (M ⧸ Q) → (M ⧸ P) × LinearMap.ker π := fun y ↦
      (π y, ⟨y - (Submodule.factor_surjective hQP (π y)).choose, by
        rw [LinearMap.mem_ker, map_sub]
        have hch := (Submodule.factor_surjective hQP (π y)).choose_spec
        change π y - Submodule.factor hQP _ = 0
        rw [hch, sub_self]⟩)
    refine Finite.of_injective g fun y₁ y₂ h ↦ ?_
    have h1 : π y₁ = π y₂ := congrArg Prod.fst h
    have h2 : y₁ - (Submodule.factor_surjective hQP (π y₁)).choose =
        y₂ - (Submodule.factor_surjective hQP (π y₂)).choose := congrArg (fun p ↦ p.2.1) h
    rw [h1] at h2; exact sub_left_inj.mp h2

/-! ### Concrete ordinary projector `ordProjQ` on `formsOverChar` / `cuspFormsOverChar` -/

section HeckeProd

variable {F : Type*} [Field F] [NumberField F]

/-- Product `U_S = ∏_{𝔭 ∈ S} heckeQ k 𝔫 ψ 𝔭` on formal `q`-expansions over `A` (order-independent
by `heckeQ_comm_end`). -/
def heckeQProd {A : Type*} [CommRing A] (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (ψ : NarrowRayClassGroup 𝔫 →* Aˣ) (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Module.End A (QExpansion F A) :=
  S.noncommProd
    (fun 𝔭 ↦ heckeQ k 𝔫 ψ ⟨𝔭.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔭.ne_bot⟩)
    (fun 𝔭 _ 𝔮 _ _ ↦ heckeQ_comm_end k 𝔫 ψ 𝔭.isPrime 𝔮.isPrime)

theorem heckeQProd_empty {A : Type*} [CommRing A] (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (ψ : NarrowRayClassGroup 𝔫 →* Aˣ) :
    heckeQProd k 𝔫 ψ ∅ = 1 :=
  Finset.noncommProd_empty _ _

theorem heckeQProd_insert {A : Type*} [CommRing A] [DecidableEq (HeightOneSpectrum (𝓞 F))]
    (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) (ψ : NarrowRayClassGroup 𝔫 →* Aˣ)
    {𝔭 : HeightOneSpectrum (𝓞 F)} {S : Finset (HeightOneSpectrum (𝓞 F))} (h𝔭 : 𝔭 ∉ S) :
    heckeQProd k 𝔫 ψ (insert 𝔭 S) =
      heckeQ k 𝔫 ψ ⟨𝔭.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔭.ne_bot⟩ * heckeQProd k 𝔫 ψ S :=
  Finset.noncommProd_insert_of_notMem S 𝔭 _ _ h𝔭

theorem heckeQProd_singleton {A : Type*} [CommRing A] (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (ψ : NarrowRayClassGroup 𝔫 →* Aˣ) (𝔭 : HeightOneSpectrum (𝓞 F)) :
    heckeQProd k 𝔫 ψ {𝔭} =
      heckeQ k 𝔫 ψ ⟨𝔭.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔭.ne_bot⟩ :=
  Finset.noncommProd_singleton _ _

theorem heckeQProd_mem_of_stable {A : Type*} [CommRing A] (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (ψ : NarrowRayClassGroup 𝔫 →* Aˣ) (S : Finset (HeightOneSpectrum (𝓞 F)))
    {M : Submodule A (QExpansion F A)}
    (hM : ∀ 𝔭 ∈ S, ∀ c ∈ M,
      heckeQ k 𝔫 ψ ⟨𝔭.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔭.ne_bot⟩ c ∈ M)
    {c : QExpansion F A} (hc : c ∈ M) :
    heckeQProd k 𝔫 ψ S c ∈ M := by
  classical
  induction S using Finset.induction_on generalizing c with
  | empty => rw [heckeQProd_empty]; exact hc
  | insert 𝔭 S h𝔭 ih =>
    rw [heckeQProd_insert k 𝔫 ψ h𝔭, mul_apply_eq_comp]
    exact hM 𝔭 (Finset.mem_insert_self 𝔭 S) _
      (ih (fun 𝔮 h𝔮 ↦ hM 𝔮 (Finset.mem_insert_of_mem h𝔮)) hc)

end HeckeProd

section TotallyReal

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem heckeQProd_mem_formsOverChar (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫 : (Ideal (𝓞 F))⁰} {A : Type*} [CommRing A] {ψ : NarrowRayClassGroup 𝔫 →* Aˣ}
    {S : Finset (HeightOneSpectrum (𝓞 F))} (hS : ∀ 𝔭 ∈ S, 𝔭.asIdeal ∣ 𝔫.1)
    {c : QExpansion F A} (hc : c ∈ formsOverChar P k 𝔫 A ψ) :
    heckeQProd k 𝔫 ψ S c ∈ formsOverChar P k 𝔫 A ψ :=
  heckeQProd_mem_of_stable k 𝔫 ψ S
    (fun 𝔭 h𝔭 _ hc' ↦ heckeQ_mem_formsOverChar_of_dvd P hk 𝔭.isPrime (hS 𝔭 h𝔭) hc') hc

theorem heckeQProd_mem_cuspFormsOverChar (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫 : (Ideal (𝓞 F))⁰} {A : Type*} [CommRing A] {ψ : NarrowRayClassGroup 𝔫 →* Aˣ}
    {S : Finset (HeightOneSpectrum (𝓞 F))} (hS : ∀ 𝔭 ∈ S, 𝔭.asIdeal ∣ 𝔫.1)
    {c : QExpansion F A} (hc : c ∈ cuspFormsOverChar P k 𝔫 A ψ) :
    heckeQProd k 𝔫 ψ S c ∈ cuspFormsOverChar P k 𝔫 A ψ :=
  heckeQProd_mem_of_stable k 𝔫 ψ S
    (fun 𝔭 h𝔭 _ hc' ↦ heckeQ_mem_cuspFormsOverChar_of_dvd P hk 𝔭.isPrime (hS 𝔭 h𝔭) hc') hc

/-- Concrete Hida ordinary projector `ordProjQ` on any `heckeQProd`-stable finite submodule
`M ≤ QExpansion F A` (e.g. `formsOverChar` or `cuspFormsOverChar`), over a Noetherian
`I`-adically complete ring `A` with finite residue ring `A ⧸ I`. Zero import of `FiniteDim`. -/
def ordProjQ {A : Type*} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
    [IsAdicComplete I A] [Finite (A ⧸ I)] (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (ψ : NarrowRayClassGroup 𝔫 →* Aˣ) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (M : Submodule A (QExpansion F A)) [Module.Finite A M]
    (hM : ∀ c ∈ M, heckeQProd k 𝔫 ψ S c ∈ M) : Module.End A M :=
  letI : IsAdicComplete I M := isAdicComplete_of_finite I
  hidaProjector I (finite_quot_pow_smul_top I) (LinearMap.restrict (heckeQProd k 𝔫 ψ S) hM)

/-- Ordinary projector on `formsOverChar P k 𝔫 A ψ` for primes `S` dividing `𝔫` (DK §7.2.9). -/
def ordProjForms (P : PolarizationData F) {A : Type*} [CommRing A] [IsNoetherianRing A]
    (I : Ideal A) [IsAdicComplete I A] [Finite (A ⧸ I)] {k : ℤ} (hk : 1 ≤ k)
    (𝔫 : (Ideal (𝓞 F))⁰) (ψ : NarrowRayClassGroup 𝔫 →* Aˣ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (hS : ∀ 𝔭 ∈ S, 𝔭.asIdeal ∣ 𝔫.1)
    [Module.Finite A (formsOverChar P k 𝔫 A ψ)] :
    Module.End A (formsOverChar P k 𝔫 A ψ) :=
  ordProjQ I k 𝔫 ψ S (formsOverChar P k 𝔫 A ψ)
    (fun _ hc ↦ heckeQProd_mem_formsOverChar P hk hS hc)

/-- Ordinary projector on `cuspFormsOverChar P k 𝔫 A ψ` for primes `S` dividing `𝔫` (DK §7.2.9). -/
def ordProjCuspForms (P : PolarizationData F) {A : Type*} [CommRing A] [IsNoetherianRing A]
    (I : Ideal A) [IsAdicComplete I A] [Finite (A ⧸ I)] {k : ℤ} (hk : 1 ≤ k)
    (𝔫 : (Ideal (𝓞 F))⁰) (ψ : NarrowRayClassGroup 𝔫 →* Aˣ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (hS : ∀ 𝔭 ∈ S, 𝔭.asIdeal ∣ 𝔫.1)
    [Module.Finite A (cuspFormsOverChar P k 𝔫 A ψ)] :
    Module.End A (cuspFormsOverChar P k 𝔫 A ψ) :=
  ordProjQ I k 𝔫 ψ S (cuspFormsOverChar P k 𝔫 A ψ)
    (fun _ hc ↦ heckeQProd_mem_cuspFormsOverChar P hk hS hc)

/-- Space of `S`-ordinary modular forms `e_S M_k(𝔫, A, ψ)` inside `QExpansion F A`. -/
def ordFormsOverChar (P : PolarizationData F) {A : Type*} [CommRing A] [IsNoetherianRing A]
    (I : Ideal A) [IsAdicComplete I A] [Finite (A ⧸ I)] {k : ℤ} (hk : 1 ≤ k)
    (𝔫 : (Ideal (𝓞 F))⁰) (ψ : NarrowRayClassGroup 𝔫 →* Aˣ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (hS : ∀ 𝔭 ∈ S, 𝔭.asIdeal ∣ 𝔫.1)
    [Module.Finite A (formsOverChar P k 𝔫 A ψ)] : Submodule A (QExpansion F A) :=
  (LinearMap.range (ordProjForms P I hk 𝔫 ψ S hS)).map (formsOverChar P k 𝔫 A ψ).subtype

/-- Space of `S`-ordinary cusp forms `e_S S_k(𝔫, A, ψ)` inside `QExpansion F A`. -/
def ordCuspFormsOverChar (P : PolarizationData F) {A : Type*} [CommRing A] [IsNoetherianRing A]
    (I : Ideal A) [IsAdicComplete I A] [Finite (A ⧸ I)] {k : ℤ} (hk : 1 ≤ k)
    (𝔫 : (Ideal (𝓞 F))⁰) (ψ : NarrowRayClassGroup 𝔫 →* Aˣ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (hS : ∀ 𝔭 ∈ S, 𝔭.asIdeal ∣ 𝔫.1)
    [Module.Finite A (cuspFormsOverChar P k 𝔫 A ψ)] : Submodule A (QExpansion F A) :=
  (LinearMap.range (ordProjCuspForms P I hk 𝔫 ψ S hS)).map (cuspFormsOverChar P k 𝔫 A ψ).subtype

/-- `ordProjForms` and `ordProjCuspForms` agree on `cuspFormsOverChar ≤ formsOverChar`. -/
theorem ordProjCuspForms_coe_eq (P : PolarizationData F) {A : Type*} [CommRing A]
    [IsNoetherianRing A] (I : Ideal A) [IsAdicComplete I A] [Finite (A ⧸ I)] {k : ℤ} (hk : 1 ≤ k)
    (𝔫 : (Ideal (𝓞 F))⁰) (ψ : NarrowRayClassGroup 𝔫 →* Aˣ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (hS : ∀ 𝔭 ∈ S, 𝔭.asIdeal ∣ 𝔫.1)
    [Module.Finite A (formsOverChar P k 𝔫 A ψ)]
    [Module.Finite A (cuspFormsOverChar P k 𝔫 A ψ)]
    (c : cuspFormsOverChar P k 𝔫 A ψ) :
    (ordProjCuspForms P I hk 𝔫 ψ S hS c : QExpansion F A) =
      ordProjForms P I hk 𝔫 ψ S hS ⟨c.1, cuspFormsOverChar_le_formsOverChar P k 𝔫 A ψ c.2⟩ := by
  have : IsAdicComplete I (formsOverChar P k 𝔫 A ψ) := isAdicComplete_of_finite I
  have : IsAdicComplete I (cuspFormsOverChar P k 𝔫 A ψ) := isAdicComplete_of_finite I
  let incl : cuspFormsOverChar P k 𝔫 A ψ →ₗ[A] formsOverChar P k 𝔫 A ψ :=
    Submodule.inclusion (cuspFormsOverChar_le_formsOverChar P k 𝔫 A ψ)
  exact congrArg Subtype.val (LinearMap.congr_fun
    (hidaProjector_map I (finite_quot_pow_smul_top I) (finite_quot_pow_smul_top I) incl rfl) c)

omit [NumberField.IsTotallyReal F] in
/-- **DK Remark 8.20 congruence preservation**: for primes `S` dividing `𝔫` and any ideal `J` of
`A`, `ordProjQ` preserves non-constant Fourier-coefficient congruences `CoeffModEq J`. -/
theorem ordProjQ_coeffModEq {A : Type*} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
    [IsAdicComplete I A] [Finite (A ⧸ I)] {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {ψ : NarrowRayClassGroup 𝔫 →* Aˣ} {S : Finset (HeightOneSpectrum (𝓞 F))}
    (hS : ∀ 𝔭 ∈ S, 𝔭.asIdeal ∣ 𝔫.1) {M : Submodule A (QExpansion F A)} [Module.Finite A M]
    (hM : ∀ c ∈ M, heckeQProd k 𝔫 ψ S c ∈ M) {J : Ideal A} {c₁ c₂ : M}
    (hcong : QExpansion.CoeffModEq J c₁.1 c₂.1) :
    QExpansion.CoeffModEq J (ordProjQ I k 𝔫 ψ S M hM c₁).1 (ordProjQ I k 𝔫 ψ S M hM c₂).1 := by
  have : IsAdicComplete I M := isAdicComplete_of_finite I
  have hfinM := finite_quot_pow_smul_top (R := A) (M := M) I
  have hstep : ∀ (x y : QExpansion F A), QExpansion.CoeffModEq J x y →
      QExpansion.CoeffModEq J (heckeQProd k 𝔫 ψ S x) (heckeQProd k 𝔫 ψ S y) := by
    clear hM; classical
    induction S using Finset.induction_on with
    | empty => intro x y h; rw [heckeQProd_empty]; exact h
    | insert 𝔭 S h𝔭 ih =>
      intro x y h
      rw [heckeQProd_insert k 𝔫 ψ h𝔭, mul_apply_eq_comp, mul_apply_eq_comp]
      have hchar : charOnIdeal ψ 𝔭.asIdeal = 0 := charOnIdeal_eq_zero_of_not_coprime ψ
        (not_mem_integralIdealsPrimeTo_of_dvd (𝔮 := ⟨𝔭.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔭.ne_bot⟩)
          𝔭.isPrime (hS 𝔭 (Finset.mem_insert_self 𝔭 S)))
      intro 𝔪
      have hprev := ih (fun 𝔮 h𝔮 ↦ hS 𝔮 (Finset.mem_insert_of_mem h𝔮)) x y h
      simpa [heckeQ, QExpansion.coeff, hchar] using
        hprev (𝔪 * ⟨𝔭.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔭.ne_bot⟩)
  have hpow : ∀ n : ℕ, QExpansion.CoeffModEq J
      (((LinearMap.restrict (heckeQProd k 𝔫 ψ S) hM) ^ n) c₁).1
      (((LinearMap.restrict (heckeQProd k 𝔫 ψ S) hM) ^ n) c₂).1 := fun n ↦ by
    induction n with
    | zero => exact hcong
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]; exact hstep _ _ ih
  intro 𝔪
  have hhausQ : IsHausdorff I (A ⧸ J) :=
    IsHausdorff.of_le_jacobson I (A ⧸ J) (IsAdicComplete.le_jacobson I)
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  refine hhausQ.haus _ fun r ↦ ?_
  have := hfinM r
  set U := LinearMap.restrict (heckeQProd k 𝔫 ψ S) hM
  set N := Nat.card (Module.End A (M ⧸ (I ^ r • ⊤ : Submodule A M)))
  have hdiff : ordProjQ I k 𝔫 ψ S M hM (c₁ - c₂) - (U ^ N.factorial) (c₁ - c₂) ∈
      (I ^ r • ⊤ : Submodule A M) := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
    have h1 := LinearMap.congr_fun (hidaProjector_mkQ I hfinM U r) (c₁ - c₂)
    rw [← finIdempotent_eq_pow_factorial (modPowEnd I U r) le_rfl] at h1
    exact h1.trans (LinearMap.congr_fun (modPowEnd_pow_mkQ I U r N.factorial) (c₁ - c₂))
  have hcoeff_mem : ∀ z ∈ (I ^ r • ⊤ : Submodule A M), z.1.coeff 𝔪 ∈ I ^ r := fun _ hz ↦
    Submodule.smul_induction_on hz
      (fun _ ha _ _ ↦ Ideal.mul_mem_right _ (I ^ r) ha) (fun _ _ hx hy ↦ Ideal.add_mem _ hx hy)
  have h1 := hcoeff_mem _ hdiff
  have h2 : ((U ^ N.factorial) c₁).1.coeff 𝔪 - ((U ^ N.factorial) c₂).1.coeff 𝔪 ∈ J := hpow N.factorial 𝔪
  have hsum : (ordProjQ I k 𝔫 ψ S M hM c₁).1.coeff 𝔪 - (ordProjQ I k 𝔫 ψ S M hM c₂).1.coeff 𝔪 =
      (ordProjQ I k 𝔫 ψ S M hM (c₁ - c₂) - (U ^ N.factorial) (c₁ - c₂)).1.coeff 𝔪 +
        (((U ^ N.factorial) c₁).1.coeff 𝔪 - ((U ^ N.factorial) c₂).1.coeff 𝔪) := by
    simp only [map_sub, Submodule.coe_sub, QExpansion.coeff, Prod.fst_sub, Pi.sub_apply]; ring
  rw [SModEq.zero, hsum, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr h2, add_zero]
  simpa using Ideal.mem_sup_left h1

end TotallyReal

end Lib.HilbertModularForms
