module

public import Lib.HilbertModularForms.Analytic.QExpansion
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Integral and group-ring valued Hilbert modular forms

Defines integral and group-ring valued Hilbert modular forms following Dasgupta–Kakde (2023,
§7.2.8, eqs. (93)–(96)):
* `integralForms P k K` (`M_k(𝔫, ℤ)`) and `integralQExp P k K` are constructed structurally via
  `AddSubgroup.comap` and `⊓`.
* `formsOver P k K A` (`M_k(𝔫, A)`) and `cuspFormsOver P k K A` (`S_k(𝔫, A)`) are realized inside
  `QExpansion F A` as the `A`-span of integral `q`-expansions.
* `formsOverChar P k 𝔫 A ψ` (`M_k(𝔫, A, ψ)`) and `cuspFormsOverChar` impose nebentypus via
  specialization along all ring homomorphisms `φ : A →+* ℂ` (for characteristic-`0` reduced
  algebras such as `R`, `Frac R`, `O`, `ℤ_p`; mod-`2` geometric forms use separate definitions).
* `QExpansion.CoeffModEq I c c'` expresses congruence of non-constant Fourier coefficients modulo
  an ideal `I` of `A` (Dasgupta–Kakde 2023, Remark 8.20).
* `formsOverChar_of_specializations` states the algebraic form of Dasgupta–Kakde (2023, Lemma 7.2)
  under finite rank of `integralQExp`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F]

/-- Congruence of non-constant Fourier coefficients modulo an ideal `I` of `A`
(DK Remark 8.20). -/
def QExpansion.CoeffModEq {A : Type*} [CommRing A] (I : Ideal A)
    (c c' : QExpansion F A) : Prop :=
  ∀ 𝔪 : (Ideal (𝓞 F))⁰, c.coeff 𝔪 - c'.coeff 𝔪 ∈ I

theorem coeffModEq_refl {A : Type*} [CommRing A] (I : Ideal A) (c : QExpansion F A) :
    QExpansion.CoeffModEq I c c := fun 𝔪 ↦ by simp

theorem coeffModEq_symm {A : Type*} [CommRing A] {I : Ideal A} {c c' : QExpansion F A}
    (h : QExpansion.CoeffModEq I c c') : QExpansion.CoeffModEq I c' c := fun 𝔪 ↦ by
  simpa using I.neg_mem (h 𝔪)

theorem coeffModEq_trans {A : Type*} [CommRing A] {I : Ideal A} {c₁ c₂ c₃ : QExpansion F A}
    (h₁₂ : QExpansion.CoeffModEq I c₁ c₂) (h₂₃ : QExpansion.CoeffModEq I c₂ c₃) :
    QExpansion.CoeffModEq I c₁ c₃ := fun 𝔪 ↦ by
  simpa using I.add_mem (h₁₂ 𝔪) (h₂₃ 𝔪)

section TotallyReal

variable [NumberField.IsTotallyReal F]

/-- The `ℂ`-subspace of `QExpansion F ℂ` obtained by taking `q`-expansions of holomorphic elements
of a submodule `M ≤ AdelicFn F`. -/
def qExpImage (P : PolarizationData F) (k : ℤ) (M : Submodule ℂ (AdelicFn F)) :
    Submodule ℂ (QExpansion F ℂ) :=
  (M.comap holomorphicSubmodule.subtype).map (qExpLinear P k)

/-- `M_k(K, ℤ)`: forms in `M_k(K)` whose DK `q`-expansion has integer coefficients (DK §7.2.8). -/
def integralForms (P : PolarizationData F) (k : ℤ) (K : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) :
    AddSubgroup (AdelicFn F) :=
  (ModularForms k K).toAddSubgroup ⊓
    (AddSubgroup.comap (qExpLinear P k).toAddMonoidHom
      (AddSubgroup.map (QExpansion.map (Int.castRingHom ℂ)) ⊤)).map
      holomorphicSubmodule.subtype.toAddMonoidHom

/-- The subgroup of integral `q`-expansions in `QExpansion F ℤ` coming from `ModularForms k K`. -/
def integralQExp (P : PolarizationData F) (k : ℤ) (K : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) :
    AddSubgroup (QExpansion F ℤ) :=
  AddSubgroup.comap (QExpansion.map (Int.castRingHom ℂ))
    (qExpImage P k (ModularForms k K)).toAddSubgroup

/-- The subgroup of integral `q`-expansions in `QExpansion F ℤ` coming from `CuspForms k K`. -/
def integralCuspQExp (P : PolarizationData F) (k : ℤ) (K : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) :
    AddSubgroup (QExpansion F ℤ) :=
  AddSubgroup.comap (QExpansion.map (Int.castRingHom ℂ))
    (qExpImage P k (CuspForms k K)).toAddSubgroup

/-- `M_k(K, A) = M_k(K, ℤ) ⊗ A` realized inside `QExpansion F A` (DK §7.2.8). -/
def formsOver (P : PolarizationData F) (k : ℤ) (K : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))
    (A : Type*) [CommRing A] : Submodule A (QExpansion F A) :=
  Submodule.span A ((QExpansion.map (Int.castRingHom A)) '' (integralQExp P k K : Set (QExpansion F ℤ)))

/-- `S_k(K, A) = S_k(K, ℤ) ⊗ A` realized inside `QExpansion F A` (DK §7.2.8). -/
def cuspFormsOver (P : PolarizationData F) (k : ℤ) (K : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))
    (A : Type*) [CommRing A] : Submodule A (QExpansion F A) :=
  Submodule.span A
    ((QExpansion.map (Int.castRingHom A)) '' (integralCuspQExp P k K : Set (QExpansion F ℤ)))

/-- `M_k(𝔫, A, ψ)` via `ℂ`-specializations: `c ∈ formsOver P k (K1 𝔫) A` such that every
`φ : A →+* ℂ` maps `c` into the `q`-expansion image of `ModularFormsChar k 𝔫 (φ ∘ ψ)`.
Intended for characteristic-`0` reduced algebras `A` (`R`, `Frac R`, `O`, `ℤ_p`). -/
def formsOverChar (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (A : Type*) [CommRing A] (ψ : NarrowRayClassGroup 𝔫 →* Aˣ) :
    Submodule A (QExpansion F A) :=
  formsOver P k (K1 𝔫) A ⊓
    ⨅ φ : A →+* ℂ,
      (qExpImage P k (ModularFormsChar k 𝔫 ((Units.map φ.toMonoidHom).comp ψ))).comap
        (QExpansion.mapSemilinear φ)

/-- `S_k(𝔫, A, ψ)` via `ℂ`-specializations (DK §7.2.8). -/
def cuspFormsOverChar (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (A : Type*) [CommRing A] (ψ : NarrowRayClassGroup 𝔫 →* Aˣ) :
    Submodule A (QExpansion F A) :=
  cuspFormsOver P k (K1 𝔫) A ⊓
    ⨅ φ : A →+* ℂ,
      (qExpImage P k (CuspFormsChar k 𝔫 ((Units.map φ.toMonoidHom).comp ψ))).comap
        (QExpansion.mapSemilinear φ)

/-! ### Structural inclusions and basic theorems -/

theorem cuspFormsOver_le_formsOver (P : PolarizationData F) (k : ℤ)
    (K : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) (A : Type*) [CommRing A] :
    cuspFormsOver P k K A ≤ formsOver P k K A :=
  Submodule.span_mono (Set.image_mono fun _ hc ↦
    Submodule.map_mono (Submodule.comap_mono (CuspForms_le_ModularForms k K)) hc)

theorem formsOverChar_le_formsOver (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (A : Type*) [CommRing A] (ψ : NarrowRayClassGroup 𝔫 →* Aˣ) :
    formsOverChar P k 𝔫 A ψ ≤ formsOver P k (K1 𝔫) A := inf_le_left

theorem cuspFormsOverChar_le_cuspFormsOver (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (A : Type*) [CommRing A] (ψ : NarrowRayClassGroup 𝔫 →* Aˣ) :
    cuspFormsOverChar P k 𝔫 A ψ ≤ cuspFormsOver P k (K1 𝔫) A := inf_le_left

theorem cuspFormsOverChar_le_formsOverChar (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (A : Type*) [CommRing A] (ψ : NarrowRayClassGroup 𝔫 →* Aˣ) :
    cuspFormsOverChar P k 𝔫 A ψ ≤ formsOverChar P k 𝔫 A ψ :=
  inf_le_inf (cuspFormsOver_le_formsOver P k (K1 𝔫) A) <| iInf_mono fun φ ↦
    Submodule.comap_mono <| Submodule.map_mono <| Submodule.comap_mono <|
      CuspFormsChar_le_ModularFormsChar k 𝔫 ((Units.map φ.toMonoidHom).comp ψ)

theorem mem_qExpImage_iff (P : PolarizationData F) (k : ℤ)
    {M : Submodule ℂ (AdelicFn F)} (hM : M ≤ holomorphicSubmodule) {c : QExpansion F ℂ} :
    c ∈ qExpImage P k M ↔ ∃ f ∈ M, qExp P k f = c :=
  ⟨fun ⟨⟨f, _⟩, hfM, hq⟩ ↦ ⟨f, hfM, hq⟩, fun ⟨f, hfM, hq⟩ ↦ ⟨⟨f, hM hfM⟩, hfM, hq⟩⟩

theorem mem_integralForms_iff (P : PolarizationData F) (k : ℤ)
    (K : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) {f : AdelicFn F} :
    f ∈ integralForms P k K ↔
      f ∈ ModularForms k K ∧ ∃ c : QExpansion F ℤ, QExpansion.map (Int.castRingHom ℂ) c = qExp P k f :=
  ⟨fun ⟨hf, _, ⟨c, _, hc⟩, hg⟩ ↦ ⟨hf, c, hc.trans (congrArg (qExp P k) hg)⟩,
   fun ⟨hf, c, hc⟩ ↦ ⟨hf, ⟨⟨f, ModularForms_le_holomorphic k K hf⟩, ⟨c, trivial, hc⟩, rfl⟩⟩⟩

theorem mem_formsOverChar_iff (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    {A : Type*} [CommRing A] {ψ : NarrowRayClassGroup 𝔫 →* Aˣ} {c : QExpansion F A} :
    c ∈ formsOverChar P k 𝔫 A ψ ↔
      c ∈ formsOver P k (K1 𝔫) A ∧
        ∀ φ : A →+* ℂ, QExpansion.map φ c ∈
          qExpImage P k (ModularFormsChar k 𝔫 ((Units.map φ.toMonoidHom).comp ψ)) := by
  simp [formsOverChar, Submodule.mem_iInf]

theorem integralQExp_saturated (P : PolarizationData F) (k : ℤ)
    (K : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) {n : ℤ} (hn : n ≠ 0) {c : QExpansion F ℤ}
    (hnc : n • c ∈ integralQExp P k K) : c ∈ integralQExp P k K := by
  change QExpansion.map (Int.castRingHom ℂ) c ∈ qExpImage P k (ModularForms k K)
  have hnc' : (n : ℂ) • QExpansion.map (Int.castRingHom ℂ) c ∈ qExpImage P k (ModularForms k K) :=
    (show (n : ℂ) • QExpansion.map (Int.castRingHom ℂ) c = n • QExpansion.map (Int.castRingHom ℂ) c by
      ext <;> simp [zsmul_eq_mul]) ▸ (by rw [← map_zsmul]; exact hnc)
  simpa [smul_smul, Int.cast_ne_zero.mpr hn] using (qExpImage P k (ModularForms k K)).smul_mem (n : ℂ)⁻¹ hnc'

theorem map_mem_formsOver (P : PolarizationData F) (k : ℤ)
    (K : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) {c : QExpansion F A} (hc : c ∈ formsOver P k K A) :
    QExpansion.map φ c ∈ formsOver P k K B := by
  induction hc using Submodule.span_induction with
  | mem _ hy => rcases hy with ⟨x, hx, rfl⟩; rw [← QExpansion.map_comp, show φ.comp (Int.castRingHom A) = Int.castRingHom B from RingHom.ext_int _ _]; exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => simp
  | add _ _ _ _ hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
  | smul a x _ hx => change QExpansion.map φ (a • x) ∈ _; rw [← QExpansion.mapSemilinear_apply φ (a • x), (QExpansion.mapSemilinear φ).map_smulₛₗ, QExpansion.mapSemilinear_apply]; exact Submodule.smul_mem _ (φ a) hx

theorem map_mem_formsOverChar (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    {ψ : NarrowRayClassGroup 𝔫 →* Aˣ} {c : QExpansion F A}
    (hc : c ∈ formsOverChar P k 𝔫 A ψ) :
    QExpansion.map φ c ∈ formsOverChar P k 𝔫 B ((Units.map φ.toMonoidHom).comp ψ) := by
  rw [mem_formsOverChar_iff] at hc ⊢; refine ⟨map_mem_formsOver P k (K1 𝔫) φ hc.1, fun φ' ↦ ?_⟩
  rw [← QExpansion.map_comp]; have h := hc.2 (φ'.comp φ)
  rwa [show (Units.map (φ'.comp φ).toMonoidHom).comp ψ = (Units.map φ'.toMonoidHom).comp ((Units.map φ.toMonoidHom).comp ψ) by ext; simp] at h

private lemma exists_finset_linIndep_restrict {I : Type*} :
    ∀ {r : ℕ} (v : Fin r → (I → ℤ)), LinearIndependent ℤ v → ∃ S : Finset I, LinearIndependent ℤ (fun i : Fin r ↦ fun s : S ↦ v i s.1)
  | 0, _, _ => ⟨∅, linearIndependent_empty_type⟩
  | k + 1, v, hv => by
    classical
    obtain ⟨S, hS⟩ := exists_finset_linIndep_restrict (v ∘ Fin.castSucc) (hv.comp Fin.castSucc (Fin.castSucc_injective k))
    by_cases h : LinearIndependent ℤ (fun i : Fin (k + 1) ↦ fun s : S ↦ v i s.1)
    · exact ⟨S, h⟩
    · rw [Fintype.linearIndependent_iff] at h hS; push Not at h; obtain ⟨c, hc0, j0, hj0⟩ := h
      have hlast : c (Fin.last k) ≠ 0 := fun h0 ↦ hj0 (Fin.lastCases h0 (hS (fun i ↦ c i.castSucc) (funext fun s ↦ by simpa [Fin.sum_univ_castSucc, h0] using congr_fun hc0 s)) j0)
      let w : I → ℤ := ∑ i : Fin (k + 1), c i • v i
      obtain ⟨i0, hi0⟩ := Function.ne_iff.mp (fun hw0 ↦ hlast (Fintype.linearIndependent_iff.mp hv c hw0 (Fin.last k)))
      refine ⟨insert i0 S, Fintype.linearIndependent_iff.mpr fun a ha ↦ ?_⟩
      let m := c (Fin.last k); let d (i : Fin k) : ℤ := a (Fin.last k) * c i.castSucc - m * a i.castSucc
      have hu : ∑ i : Fin k, d i • v i.castSucc = a (Fin.last k) • w - m • (∑ i : Fin (k + 1), a i • v i) := by
        ext t; simp only [d, w, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, m, sub_mul, Finset.sum_sub_distrib]; rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]; simp only [mul_add, Finset.mul_sum]; ring_nf
      have hd : ∀ i : Fin k, d i = 0 := hS d (funext fun s ↦ by
        have h1 := congr_fun hc0 s; have h2 := congr_fun ha ⟨s.1, Finset.mem_insert_of_mem s.2⟩; have h3 := congr_fun hu s.1
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Pi.sub_apply, Function.comp_apply, w] at h1 h2 h3 ⊢; change ∑ i : Fin k, d i * v i.castSucc s.1 = 0; rw [h3, h1, h2]; ring)
      have ha_i0 := congr_fun ha ⟨i0, Finset.mem_insert_self i0 S⟩; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ha_i0
      have ha_last : a (Fin.last k) = 0 := (mul_eq_zero.mp (by have h3 := congr_fun hu i0; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, hd, zero_mul, Finset.sum_const_zero, ha_i0, mul_zero, sub_zero] at h3; exact h3.symm)).resolve_right hi0
      exact Fin.lastCases ha_last fun j ↦ (mul_eq_zero.mp (by have := hd j; simp only [d, ha_last, zero_mul, zero_sub, neg_eq_zero] at this; exact this)).resolve_left hlast

private def restrictFinset {I : Type*} (S : Finset I) : (I → ℤ) →ₗ[ℤ] (S → ℤ) := ⟨⟨fun x s ↦ x s.1, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

private def satSub {I : Type*} (L : Submodule ℤ (I → ℤ)) (S : Finset I) : Submodule ℤ (S → ℤ) where
  carrier := { y | ∃ n : ℤ, n ≠ 0 ∧ n • y ∈ L.map (restrictFinset S) }
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  add_mem' := fun ⟨n₁, hn₁, hy₁⟩ ⟨n₂, hn₂, hy₂⟩ ↦ ⟨n₁ * n₂, mul_ne_zero hn₁ hn₂, by rw [smul_add, show (n₁ * n₂) • _ = n₂ • (n₁ • _) by rw [mul_comm, mul_smul], mul_smul]; exact Submodule.add_mem _ (Submodule.smul_mem _ n₂ hy₁) (Submodule.smul_mem _ n₁ hy₂)⟩
  smul_mem' := fun c _ ⟨n, hn, hy⟩ ↦ ⟨n, hn, by rw [smul_comm]; exact Submodule.smul_mem _ c hy⟩

private lemma finite_quotSat {I : Type*} (L : Submodule ℤ (I → ℤ)) (S : Finset I) :
    Finite (satSub L S ⧸ (L.map (restrictFinset S)).comap (satSub L S).subtype) := by
  classical
  let P := (L.map (restrictFinset S)).comap (satSub L S).subtype; let Q := satSub L S ⧸ P
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (satSub L S); let s_sub (y : s) : satSub L S := ⟨y.1, hs ▸ Submodule.subset_span y.2⟩
  let M : ℕ := ∏ y : s, (Classical.choose (s_sub y).2).natAbs
  have hM0 : M ≠ 0 := Finset.prod_ne_zero_iff.mpr fun y _ ↦ Int.natAbs_ne_zero.mpr (Classical.choose_spec (s_sub y).2).1
  have hM_kill : ∀ y : s, (M : ℤ) • (Submodule.Quotient.mk (s_sub y) : Q) = 0 := fun y ↦ by
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    obtain ⟨k, hk⟩ : Classical.choose (s_sub y).2 ∣ (M : ℤ) := dvd_trans (Int.dvd_natAbs.mpr dvd_rfl) (Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem _ (Finset.mem_univ y)))
    change (M : ℤ) • y.1 ∈ L.map (restrictFinset S); rw [hk, mul_comm, mul_smul]; exact Submodule.smul_mem _ k (Classical.choose_spec (s_sub y).2).2
  refine Finite.of_surjective (fun f : s → Fin M ↦ ∑ y : s, (f y : ℤ) • (Submodule.Quotient.mk (s_sub y) : Q)) fun q ↦ ?_
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨c, -, hcz⟩ := Submodule.mem_span_finset.mp (show z.1 ∈ Submodule.span ℤ (s : Set (↥S → ℤ)) from hs.symm ▸ z.2)
  have hpos : (0 : ℤ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM0)
  have hlt : ∀ y : s, (c y.1 % (M : ℤ)).toNat < M := fun y ↦ by rw [← Int.ofNat_lt, Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')]; exact Int.emod_lt_of_pos _ hpos
  refine ⟨fun y ↦ ⟨(c y.1 % (M : ℤ)).toNat, hlt y⟩, ?_⟩
  rw [show z = ∑ y : s, c y.1 • s_sub y from Subtype.ext (by simpa [s_sub, smul_eq_mul] using (Finset.sum_attach s (fun x ↦ c x • x)).trans hcz |>.symm)]
  change _ = P.mkQ (∑ y : s, c y.1 • s_sub y); rw [map_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [LinearMap.map_smul, show ((⟨(c y.1 % (M : ℤ)).toNat, hlt y⟩ : Fin M) : ℤ) = c y.1 % (M : ℤ) by simp [Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')]]
  conv_rhs => rw [← Int.emod_add_mul_ediv (c y.1) M, add_smul, mul_comm, mul_smul]
  change _ = _ + (c y.1 / M) • ((M : ℤ) • (Submodule.Quotient.mk (s_sub y) : Q)); rw [hM_kill, smul_zero, add_zero]; rfl
private lemma exists_finset_saturated_aux {I : Type*} (L : Submodule ℤ (I → ℤ))
    (hsat : ∀ (n : ℤ) (x : I → ℤ), n ≠ 0 → n • x ∈ L → x ∈ L) (S₀ : Finset I) (hS₀ : ∀ x ∈ L, (∀ s ∈ S₀, x s = 0) → x = 0) :
    ∀ (k : ℕ) (S : Finset I), S₀ ⊆ S → Nat.card (satSub L S ⧸ (L.map (restrictFinset S)).comap (satSub L S).subtype) = k →
      ∃ S' : Finset I, S₀ ⊆ S' ∧ ∀ (m : ℤ) (y : S' → ℤ), m ≠ 0 → m • y ∈ L.map (restrictFinset S') → y ∈ L.map (restrictFinset S') := by
  classical
  intro k; induction k using Nat.strong_induction_on with | ind k ih =>
  intro S hSS₀ hk; let Q := satSub L S ⧸ (L.map (restrictFinset S)).comap (satSub L S).subtype; have : Finite Q := finite_quotSat L S
  by_cases htriv : Subsingleton Q
  · exact ⟨S, hSS₀, fun m y hm hmy ↦ by have hq0 : (Submodule.Quotient.mk ⟨y, m, hm, hmy⟩ : Q) = 0 := Subsingleton.elim _ _; rwa [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hq0⟩
  · rw [not_subsingleton_iff_nontrivial] at htriv; obtain ⟨q₀, hq₀⟩ := exists_ne (0 : Q)
    let m := addOrderOf q₀; have hm1 : 1 < m := Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨(addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite q₀)).ne', fun h ↦ hq₀ (by simpa [m, h] using addOrderOf_nsmul_eq_zero q₀)⟩
    let p := m.minFac; have hp_prime : Nat.Prime p := Nat.minFac_prime hm1.ne'; have hp_dvd : p ∣ m := Nat.minFac_dvd m; have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero; let q : Q := (m / p) • q₀
    have hq_ne : q ≠ 0 := fun hq0' ↦ (Nat.div_lt_self (by omega) hp_prime.one_lt).not_ge (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (by omega) hp_dvd) hp_prime.pos) (addOrderOf_dvd_of_nsmul_eq_zero hq0'))
    have hpq : (p : ℤ) • q = 0 := by change (p : ℕ) • ((m / p) • q₀) = 0; rw [← mul_smul, Nat.mul_div_cancel' hp_dvd, addOrderOf_nsmul_eq_zero]
    obtain ⟨y, hyq⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨x, hxL, hxy⟩ := Submodule.mem_map.mp (show (p : ℤ) • y.1 ∈ L.map (restrictFinset S) by have : (Submodule.Quotient.mk ((p : ℤ) • y) : Q) = 0 := (by rw [Submodule.Quotient.mk_smul, hyq, hpq]); rwa [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at this)
    have hx_not_div : ¬ ∀ i : I, (p : ℤ) ∣ x i := fun hdiv ↦ by
      choose x' hx' using hdiv; have hpx' : (p : ℤ) • x' = x := funext fun i ↦ by simp [hx']
      apply hq_ne; rw [← hyq, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]; exact Submodule.mem_map.mpr ⟨x', hsat p x' hp0 (hpx'.symm ▸ hxL), smul_right_injective (S → ℤ) hp0 (by dsimp; rw [← map_smul, hpx', hxy])⟩
    push Not at hx_not_div; obtain ⟨i0, hi0⟩ := hx_not_div; let S' := insert i0 S; have hSS' : S ⊆ S' := Finset.subset_insert i0 S
    have hS_inj : ∀ z ∈ L, restrictFinset S z = 0 → z = 0 := fun z hzL hz0 ↦ hS₀ z hzL fun s hs ↦ congr_fun hz0 ⟨s, hSS₀ hs⟩
    let Q' := satSub L S' ⧸ (L.map (restrictFinset S')).comap (satSub L S').subtype; have : Finite Q' := finite_quotSat L S'
    let res : (S' → ℤ) →ₗ[ℤ] (S → ℤ) := ⟨⟨fun z s ↦ z ⟨s.1, hSS' s.2⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    have hres_map : ∀ {z'} {n : ℤ}, n • z' ∈ L.map (restrictFinset S') → n • res z' ∈ L.map (restrictFinset S) := fun hz' ↦ by obtain ⟨u, huL, hu⟩ := Submodule.mem_map.mp hz'; exact Submodule.mem_map.mpr ⟨u, huL, by ext s; simpa [res, restrictFinset] using congr_fun hu ⟨s.1, hSS' s.2⟩⟩
    let resSat : satSub L S' →ₗ[ℤ] satSub L S := ⟨⟨fun z' ↦ ⟨res z'.1, z'.2.choose, z'.2.choose_spec.1, hres_map z'.2.choose_spec.2⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    let φ : Q' →ₗ[ℤ] Q := Submodule.mapQ _ _ resSat fun z' hz' ↦ Submodule.mem_comap.mpr (by simpa [resSat] using hres_map (n := 1) (by simpa using Submodule.mem_comap.mp hz'))
    have hφ_inj : Function.Injective φ := (injective_iff_map_eq_zero φ).mpr fun q' hq' ↦ by
      obtain ⟨z', rfl⟩ := Submodule.Quotient.mk_surjective _ q'; change Submodule.Quotient.mk (resSat z') = (0 : Q) at hq'
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hq' ⊢; obtain ⟨x₁, hx₁L, hx₁⟩ := Submodule.mem_map.mp hq'; obtain ⟨n, hn, hx₂⟩ := z'.2; obtain ⟨x₂, hx₂L, hx₂eq⟩ := Submodule.mem_map.mp hx₂
      have hx₂_eq : x₂ = n • x₁ := sub_eq_zero.mp (hS_inj _ (L.sub_mem hx₂L (L.smul_mem n hx₁L)) (by ext s; have h1 := congr_fun hx₂eq ⟨s.1, hSS' s.2⟩; have h2 := congr_fun hx₁ s; simp [restrictFinset, resSat, res] at h1 h2 ⊢; rw [h1, h2]; ring))
      exact Submodule.mem_map.mpr ⟨x₁, hx₁L, smul_right_injective (S' → ℤ) hn (by dsimp; rw [← map_smul, ← hx₂_eq, hx₂eq])⟩
    have hq_not_range : q ∉ Set.range φ := by
      rintro ⟨q', hq'⟩; obtain ⟨z', rfl⟩ := Submodule.Quotient.mk_surjective _ q'
      have hdiff : res z'.1 - y.1 ∈ L.map (restrictFinset S) := by have : (Submodule.Quotient.mk (resSat z' - y) : Q) = 0 := (by rw [Submodule.Quotient.mk_sub, sub_eq_zero]; exact hq'.trans hyq.symm); rwa [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at this
      obtain ⟨x₀, hx₀L, hx₀⟩ := Submodule.mem_map.mp hdiff; obtain ⟨m', hm', hx'⟩ := (satSub L S').sub_mem z'.2 ⟨1, one_ne_zero, by rw [one_smul]; exact Submodule.mem_map_of_mem hx₀L⟩; obtain ⟨x', hx'L, hx'eq⟩ := Submodule.mem_map.mp hx'
      have hxeq : (p : ℤ) • x' = m' • x := sub_eq_zero.mp (hS_inj _ (L.sub_mem (L.smul_mem _ hx'L) (L.smul_mem _ hxL)) (by ext s; have h1 := congr_fun hx'eq ⟨s.1, hSS' s.2⟩; have h2 := congr_fun hx₀ s; have h3 := congr_fun hxy s; simp [restrictFinset, res] at h1 h2 h3 ⊢; rw [h1, h2, h3]; ring))
      have hpw' : (p : ℤ) • (z'.1 - restrictFinset S' x₀) = restrictFinset S' x := smul_right_injective (S' → ℤ) hm' (by dsimp; rw [smul_comm, ← hx'eq, ← map_smul, hxeq, map_smul])
      exact hi0 ⟨(z'.1 - restrictFinset S' x₀) ⟨i0, Finset.mem_insert_self i0 S⟩, by simpa [restrictFinset] using (congr_fun hpw' ⟨i0, Finset.mem_insert_self i0 S⟩).symm⟩
    have hlt : Nat.card Q' < k := by cases nonempty_fintype Q; cases nonempty_fintype Q'; rw [← hk, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; exact Fintype.card_lt_of_injective_of_notMem φ hφ_inj hq_not_range
    exact ih (Nat.card Q') hlt S' (hSS₀.trans hSS') rfl
private lemma exists_finset_retraction {I : Type*} (L : Submodule ℤ (I → ℤ))
    [Module.Finite ℤ L] (hsat : ∀ (n : ℤ) (x : I → ℤ), n ≠ 0 → n • x ∈ L → x ∈ L) :
    ∃ (S : Finset I) (v : S → (I → ℤ)), (∀ s, v s ∈ L) ∧ ∀ x ∈ L, x = ∑ s : S, x s.1 • v s := by
  classical
  have : Module.IsTorsionFree ℤ L := inferInstance; obtain ⟨r, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := L)
  obtain ⟨S₀, hS₀_indep⟩ := exists_finset_linIndep_restrict (fun i ↦ (b i).1) (b.linearIndependent.map' L.subtype (Submodule.ker_subtype L))
  have hS₀ : ∀ x ∈ L, (∀ s ∈ S₀, x s = 0) → x = 0 := fun x hx hx0 ↦ by
    have hzero := Fintype.linearIndependent_iff.mp hS₀_indep (b.repr ⟨x, hx⟩) (funext fun s ↦ by
      have h := congr_fun (congr_arg Subtype.val (b.sum_repr ⟨x, hx⟩)) s.1
      rw [Submodule.coe_sum, Finset.sum_apply] at h; simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul] at h
      simpa [Finset.sum_apply] using h.trans (hx0 s.1 s.2))
    exact congr_arg Subtype.val (show (⟨x, hx⟩ : L) = 0 by rw [← b.sum_repr ⟨x, hx⟩]; simp [hzero])
  obtain ⟨S, hSS₀, hS_sat⟩ := exists_finset_saturated_aux L hsat S₀ hS₀ _ S₀ (Finset.Subset.refl _) rfl
  let L_S := L.map (restrictFinset S)
  let e_S : L ≃ₗ[ℤ] L_S := LinearEquiv.ofBijective ⟨⟨fun x ↦ ⟨restrictFinset S x.1, Submodule.mem_map_of_mem x.2⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    ⟨fun a b hab ↦ Subtype.ext (sub_eq_zero.mp (hS₀ _ (L.sub_mem a.2 b.2) fun s hs ↦ by simpa [restrictFinset, sub_eq_zero] using congr_fun (Subtype.ext_iff.mp hab) ⟨s, hSS₀ hs⟩)),
     fun ⟨_, hy⟩ ↦ by obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy; exact ⟨⟨x, hx⟩, rfl⟩⟩
  obtain ⟨n, snf⟩ := L_S.smithNormalForm (Pi.basisFun ℤ S)
  have hmem : ∀ s ∈ Set.range snf.f, snf.bM s ∈ L_S := fun _ ⟨j, hj⟩ ↦ hj ▸ hS_sat (snf.a j) (snf.bM (snf.f j))
    (fun h0 ↦ snf.bN.ne_zero j (Subtype.coe_injective (by simp [snf.snf, h0]))) (snf.snf j ▸ (snf.bN j).2)
  let p : (S → ℤ) →ₗ[ℤ] L := snf.bM.constr ℤ fun s ↦ if h : s ∈ Set.range snf.f then e_S.symm ⟨snf.bM s, hmem s h⟩ else 0
  have hp_retract : ∀ x : L, p (restrictFinset S x.1) = x := fun x ↦ by
    have hcomp : p.comp L_S.subtype = e_S.symm.toLinearMap := snf.bN.ext fun j ↦ by
      change p (snf.bN j : S → ℤ) = e_S.symm (snf.bN j); rw [snf.snf j, map_smul, Module.Basis.constr_basis]; split_ifs with h
      · rw [← map_smul]; exact congrArg e_S.symm (Subtype.ext (snf.snf j).symm)
      · exact absurd ⟨j, rfl⟩ h
    exact (LinearMap.congr_fun hcomp (e_S x)).trans (e_S.symm_apply_apply x)
  refine ⟨S, fun s ↦ (p (Pi.single s (1 : ℤ))).1, fun s ↦ (p (Pi.single s (1 : ℤ))).2, fun x hx ↦ ?_⟩
  have hdecomp : restrictFinset S x = ∑ s : S, x s.1 • Pi.single s (1 : ℤ) := by ext t; simp [restrictFinset, Finset.sum_apply, Pi.single_apply]
  have hp_eq := congr_arg Subtype.val (hp_retract ⟨x, hx⟩); dsimp only at hp_eq
  rw [hdecomp, map_sum, Submodule.coe_sum] at hp_eq; simp_rw [map_smul, Submodule.coe_smul_of_tower] at hp_eq; exact hp_eq.symm

private def qExpProj {F : Type*} [Field F] [NumberField F] {R : Type*} [CommRing R]
    (S : Finset ((Ideal (𝓞 F))⁰ ⊕ NarrowClassGroup F)) (vQ : S → QExpansion F ℤ) : QExpansion F R →ₗ[R] QExpansion F R where
  toFun d := ∑ s : S, Sum.elim d.1 d.2 s.1 • QExpansion.map (Int.castRingHom R) (vQ s)
  map_add' _ _ := by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun s _ ↦ by rw [← add_smul]; cases s.1 <;> rfl
  map_smul' _ _ := by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by rw [smul_smul]; cases s.1 <;> rfl

/-- Algebraic form of DK Lemma 7.2 (eq. (94)): assuming `integralQExp` is finitely generated over
`ℤ`, for an injective product embedding `ι : A ↪ (J → O)` through which every `A →+* ℂ` factors,
a `q`-expansion over `A` lies in `formsOverChar P k 𝔫 A ψ` iff all its `O`-specializations do. -/
theorem formsOverChar_of_specializations (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    [Module.Finite ℤ (integralQExp P k (K1 𝔫))]
    {A O J : Type*} [CommRing A] [CommRing O] [Finite J]
    (ι : A →+* (J → O)) (hι : Function.Injective ι)
    (hfac : ∀ φ : A →+* ℂ, ∃ (j : J) (φ' : O →+* ℂ), φ = φ'.comp ((Pi.evalRingHom (fun _ : J ↦ O) j).comp ι))
    (ψ : NarrowRayClassGroup 𝔫 →* Aˣ) (c : QExpansion F A)
    (hO : ∀ j : J, QExpansion.map ((Pi.evalRingHom (fun _ : J ↦ O) j).comp ι) c ∈
        formsOverChar P k 𝔫 O ((Units.map ((Pi.evalRingHom (fun _ : J ↦ O) j).comp ι).toMonoidHom).comp ψ)) :
    c ∈ formsOverChar P k 𝔫 A ψ := by
  rw [mem_formsOverChar_iff]; refine ⟨?_, fun φ ↦ ?_⟩
  · classical
    have : Fintype J := Fintype.ofFinite J
    let singleQ (j : J) (d : QExpansion F O) : QExpansion F (J → O) := (fun 𝔪 ↦ Pi.single j (d.1 𝔪), fun cl ↦ Pi.single j (d.2 cl))
    have hsingle_mem : ∀ (j : J) (d : QExpansion F O), d ∈ formsOver P k (K1 𝔫) O → singleQ j d ∈ formsOver P k (K1 𝔫) (J → O) := fun j d hd ↦ by
      induction hd using Submodule.span_induction with
      | mem _ hy => rcases hy with ⟨x, hx, rfl⟩; exact (show singleQ j (QExpansion.map (Int.castRingHom O) x) =
          (Pi.single j (1 : O) : J → O) • QExpansion.map (Int.castRingHom (J → O)) x by ext 𝔪 j' <;> by_cases h : j' = j <;> simp [singleQ, h] <;> rfl) ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩)
      | zero => convert (formsOver P k (K1 𝔫) (J → O)).zero_mem; ext <;> simp [singleQ]
      | add _ _ _ _ h1 h2 => convert Submodule.add_mem _ h1 h2; ext <;> simp [singleQ, Pi.single_add]
      | smul a _ _ hy => convert Submodule.smul_mem _ (Pi.single j a : J → O) hy; ext 𝔪 j' <;> by_cases h : j' = j <;> simp [singleQ, h]
    have hc_prod : QExpansion.map ι c ∈ formsOver P k (K1 𝔫) (J → O) := by
      have hdecomp : QExpansion.map ι c = ∑ j : J, singleQ j (QExpansion.map (Pi.evalRingHom (fun _ : J ↦ O) j) (QExpansion.map ι c)) := by
        ext 𝔪 j' <;> simp [singleQ, Prod.fst_sum, Prod.snd_sum, Pi.single_apply] <;> rfl
      rw [hdecomp]; refine Submodule.sum_mem _ fun j _ ↦ hsingle_mem j _ ?_; rw [← QExpansion.map_comp]; exact ((mem_formsOverChar_iff P k 𝔫).mp (hO j)).1
    let I := (Ideal (𝓞 F))⁰ ⊕ NarrowClassGroup F
    let eQ : QExpansion F ℤ ≃ₗ[ℤ] (I → ℤ) := ⟨⟨⟨fun d ↦ Sum.elim d.1 d.2, fun _ _ ↦ by ext i; cases i <;> rfl⟩,
      fun _ _ ↦ by ext i; cases i <;> rfl⟩, fun f ↦ (fun 𝔪 ↦ f (Sum.inl 𝔪), fun cl ↦ f (Sum.inr cl)), fun _ ↦ by ext <;> rfl, fun f ↦ by ext i; cases i <;> rfl⟩
    let L : Submodule ℤ (I → ℤ) := (integralQExp P k (K1 𝔫)).toIntSubmodule.map eQ.toLinearMap
    have : Module.Finite ℤ (integralQExp P k (K1 𝔫)).toIntSubmodule := ‹Module.Finite ℤ (integralQExp P k (K1 𝔫))›; have : Module.Finite ℤ L := Module.Finite.map _ _
    have hL_sat : ∀ (n : ℤ) (x : I → ℤ), n ≠ 0 → n • x ∈ L → x ∈ L := fun n x hn hnx ↦ by
      obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hnx
      have heq : n • eQ.symm x = y := eQ.injective (by rw [map_zsmul, eQ.apply_symm_apply, ← hyx]; rfl)
      exact Submodule.mem_map.mpr ⟨eQ.symm x, integralQExp_saturated P k (K1 𝔫) hn (by rw [heq]; exact hy), eQ.apply_symm_apply x⟩
    obtain ⟨S, v, hvL, hv_eq⟩ := exists_finset_retraction L hL_sat
    let vQ : S → QExpansion F ℤ := fun s ↦ eQ.symm (v s)
    have hvQ_mem : ∀ s, vQ s ∈ integralQExp P k (K1 𝔫) := fun s ↦ by obtain ⟨y, hy, hyeq⟩ := Submodule.mem_map.mp (hvL s); simpa [vQ, ← hyeq] using (show y ∈ integralQExp P k (K1 𝔫) from hy)
    have hproj_span : qExpProj S vQ (QExpansion.map ι c) = QExpansion.map ι c := by
      suffices h : ∀ d ∈ formsOver P k (K1 𝔫) (J → O), qExpProj S vQ d = d from h _ hc_prod
      intro d hd; induction hd using Submodule.span_induction with
      | mem _ hy =>
        rcases hy with ⟨x, hx, rfl⟩
        have hxQ : x = ∑ s : S, Sum.elim x.1 x.2 s.1 • vQ s := by
          apply eQ.injective; rw [map_sum]; convert hv_eq (eQ x) (Submodule.mem_map.mpr ⟨x, hx, rfl⟩) using 1; ext i; cases i <;> simp [eQ, vQ, Finset.sum_apply, zsmul_eq_mul]
        (conv_rhs => rw [hxQ]); rw [map_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hsm := (show ((Sum.elim x.1 x.2 s.1 : ℤ) : J → O) • QExpansion.map (Int.castRingHom (J → O)) (vQ s) = Sum.elim x.1 x.2 s.1 • QExpansion.map (Int.castRingHom (J → O)) (vQ s) by ext <;> simp [zsmul_eq_mul]).trans (map_zsmul (QExpansion.map (Int.castRingHom (J → O))) (Sum.elim x.1 x.2 s.1) (vQ s)).symm
        rw [← hsm]; cases s.1 <;> rfl
      | zero => simp | add _ _ _ _ h1 h2 => rw [map_add, h1, h2] | smul _ _ _ hy => rw [map_smul, hy]
    have hproj_map : QExpansion.map ι (qExpProj S vQ c) = qExpProj S vQ (QExpansion.map ι c) := by
      change QExpansion.map ι (∑ s : S, Sum.elim c.1 c.2 s.1 • QExpansion.map (Int.castRingHom A) (vQ s)) = ∑ s : S, Sum.elim (QExpansion.map ι c).1 (QExpansion.map ι c).2 s.1 • QExpansion.map (Int.castRingHom (J → O)) (vQ s)
      rw [map_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← QExpansion.mapSemilinear_apply ι, (QExpansion.mapSemilinear ι).map_smulₛₗ, QExpansion.mapSemilinear_apply, ← QExpansion.map_comp, show ι.comp (Int.castRingHom A) = Int.castRingHom (J → O) from RingHom.ext_int _ _]; cases s.1 <;> rfl
    have hmap_inj : Function.Injective (QExpansion.map ι (F := F)) := fun d₁ d₂ h ↦ by ext 𝔪; exact hι (congr_fun (congr_arg Prod.fst h) 𝔪); exact hι (congr_fun (congr_arg Prod.snd h) 𝔪)
    rw [hmap_inj (hproj_map.trans hproj_span).symm]; exact Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨vQ s, hvQ_mem s, rfl⟩)
  · obtain ⟨j, φ', rfl⟩ := hfac φ; rw [QExpansion.map_comp]; have h := ((mem_formsOverChar_iff P k 𝔫).mp (hO j)).2 φ'
    rwa [show (Units.map (φ'.comp ((Pi.evalRingHom (fun _ : J ↦ O) j).comp ι)).toMonoidHom).comp ψ = (Units.map φ'.toMonoidHom).comp ((Units.map ((Pi.evalRingHom (fun _ : J ↦ O) j).comp ι).toMonoidHom).comp ψ) by ext; simp]

end TotallyReal

end Lib.HilbertModularForms