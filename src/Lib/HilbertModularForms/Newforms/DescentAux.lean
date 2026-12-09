module

public import Lib.HilbertModularForms.Newforms.LocalUnipotentInvariance
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Local coset-average descent trace: definitions and cusp-form invariance

Defines `descentSubgroup`, `descentIndex`, `descentTrace`, and single-place coset helpers, and
proves `finite_descentQuotient`, `descentIndex_pos`, and `descentTrace_mem_CuspForms`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-! ### Local coset-average descent trace -/

/-- The stabilizer subgroup `K₁(𝔫 / 𝔭) ∩ diag(ϖ_𝔭, 1) K₁(𝔫) diag(ϖ_𝔭⁻¹, 1)` inside `K₁(𝔫 / 𝔭)`. -/
def descentSubgroup (𝔫 : (Ideal (𝓞 F))⁰) (𝔭 : HeightOneSpectrum (𝓞 F)) :
    Subgroup (K1 (F := F) (idealDiv 𝔫 (primeIdeal0 𝔭))) :=
  ((K1 𝔫).map
    (MulAut.conj (diagGL (primeUniformizer (primeIdeal0 𝔭) 𝔭.isPrime) 1)).toMonoidHom).subgroupOf
    (K1 (idealDiv 𝔫 (primeIdeal0 𝔭)))

/-- Index `[K₁(𝔫 / 𝔭) : K₁(𝔫 / 𝔭) ∩ diag(ϖ_𝔭, 1) K₁(𝔫) diag(ϖ_𝔭⁻¹, 1)]`. -/
def descentIndex (𝔫 : (Ideal (𝓞 F))⁰) (𝔭 : HeightOneSpectrum (𝓞 F)) : ℕ :=
  Nat.card (K1 (F := F) (idealDiv 𝔫 (primeIdeal0 𝔭)) ⧸ descentSubgroup 𝔫 𝔭)

/-- Local coset-average descent trace `Φ_𝔭 : S_k(𝔫, χ) → S_k(𝔫 / 𝔭, χ₀)`. -/
def descentTrace (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) (𝔭 : HeightOneSpectrum (𝓞 F)) :
    AdelicFn F →ₗ[ℂ] AdelicFn F :=
  ∑ᶠ v : K1 (F := F) (idealDiv 𝔫 (primeIdeal0 𝔭)) ⧸ descentSubgroup 𝔫 𝔭,
    (rightTranslate (v.out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])).comp (levelLower k 𝔭)

/-! ### Pointwise adelic & single-place coset helpers -/

omit [NumberField F] [NumberField.IsTotallyReal F] in
lemma ne_zero_ideal0 (N : (Ideal (𝓞 F))⁰) : N.1 ≠ ⊥ := by
  simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero N.2

omit [NumberField.IsTotallyReal F] in
lemma not_dvd_of_ne {p q : HeightOneSpectrum (𝓞 F)} (h : p ≠ q) : ¬ p.asIdeal ∣ q.asIdeal :=
  fun hd ↦ h (HeightOneSpectrum.ext (q.isMaximal.eq_of_le p.isPrime.ne_top (Ideal.le_of_dvd hd)).symm)

omit [NumberField.IsTotallyReal F] in
lemma count_eq_zero_of_not_dvd {v : HeightOneSpectrum (𝓞 F)} {𝔡 : (Ideal (𝓞 F))⁰}
    (hndvd : ¬ v.asIdeal ∣ 𝔡.1) :
    FractionalIdeal.count F v (𝔡.1 : FractionalIdeal (𝓞 F)⁰ F) = 0 :=
  (FractionalIdeal.count_coeIdeal_eq_zero_iff (ne_zero_ideal0 𝔡)).mpr hndvd

omit [NumberField.IsTotallyReal F] in
lemma count_mul_ideal0 (v : HeightOneSpectrum (𝓞 F)) (a b : (Ideal (𝓞 F))⁰) :
    FractionalIdeal.count F v ((a * b).1 : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.count F v (a.1 : FractionalIdeal (𝓞 F)⁰ F) +
        FractionalIdeal.count F v (b.1 : FractionalIdeal (𝓞 F)⁰ F) := by
  have hne : ∀ x : (Ideal (𝓞 F))⁰, (x.1 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := fun x ↦ by
    rw [← FractionalIdeal.coe_mk0 (K := F) x]; exact Units.ne_zero _
  simpa [Submonoid.coe_mul, FractionalIdeal.coeIdeal_mul] using
    FractionalIdeal.count_mul F v (hne a) (hne b)

omit [NumberField.IsTotallyReal F] in
lemma idealDiv_mul_coprime {𝔫 𝔡 : (Ideal (𝓞 F))⁰} {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hdiv : 𝔭.asIdeal ∣ 𝔫.1) :
    idealDiv (𝔫 * 𝔡) (primeIdeal0 𝔭) = idealDiv 𝔫 (primeIdeal0 𝔭) * 𝔡 := by
  have h1 : primeIdeal0 𝔭 * idealDiv (𝔫 * 𝔡) (primeIdeal0 𝔭) =
      primeIdeal0 𝔭 * (idealDiv 𝔫 (primeIdeal0 𝔭) * 𝔡) := by
    rw [← idealDiv_spec (dvd_mul_of_dvd_left hdiv 𝔡.1), ← mul_assoc, ← idealDiv_spec hdiv]
  exact Subtype.ext (mul_left_cancel₀ (ne_zero_ideal0 (primeIdeal0 𝔭)) (congrArg Subtype.val h1))

omit [NumberField.IsTotallyReal F] in
lemma mem_completedIdeal_iff_forall_val {N : (Ideal (𝓞 F))⁰} {x : integralAdeles (𝓞 F) F} :
    x ∈ completedIdeal F N.1 ↔ ∀ v : HeightOneSpectrum (𝓞 F),
      Valued.v ((x : 𝔸ᶠ[𝓞 F, F]) v) ≤
        WithZero.exp (-(FractionalIdeal.count F v (N.1 : FractionalIdeal (𝓞 F)⁰ F))) := by
  rw [← coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal (ne_zero_ideal0 N)]
  obtain ⟨t, ht⟩ := toFractionalIdeal_surjective (FractionalIdeal.mk0 F N)
  rw [mem_finiteAdelicIdeal_iff t ht, mem_integralAdeles]
  refine forall_congr' fun v ↦ ?_
  rw [HeightOneSpectrum.mem_adicCompletionIntegers, FiniteAdeleRing.mul_apply, map_mul]
  have hord : adicOrd t v = FractionalIdeal.count F v (N.1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [← count_coe_toFractionalIdeal t v, ht, FractionalIdeal.coe_mk0]
  have htv : Valued.v ((t : 𝔸ᶠ[𝓞 F, F]) v) = WithZero.exp (-adicOrd t v) := by
    rw [adicOrd_def, neg_neg, WithZero.exp_log (valued_coe_units_apply_ne_zero t v)]
  rw [valued_coe_units_inv_apply, htv, ← WithZero.exp_neg, neg_neg, ← hord]
  exact ⟨fun h ↦ by simpa [← mul_assoc, ← WithZero.exp_add] using
      mul_le_mul_of_nonneg_left (a := WithZero.exp (-adicOrd t v)) h zero_le,
    fun h ↦ (mul_le_mul_of_nonneg_left h zero_le).trans_eq
      (by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero])⟩

omit [NumberField.IsTotallyReal F] in
lemma mem_K1_of_pointwise {N : (Ideal (𝓞 F))⁰} {M : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    (hpt : ∀ v : HeightOneSpectrum (𝓞 F), ∃ (Nv : (Ideal (𝓞 F))⁰) (kv : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]),
      kv ∈ K1 Nv ∧
      FractionalIdeal.count F v (N.1 : FractionalIdeal (𝓞 F)⁰ F) ≤
        FractionalIdeal.count F v (Nv.1 : FractionalIdeal (𝓞 F)⁰ F) ∧
      (∀ i j, (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v =
        (kv : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v) ∧
      (∀ i j, ((M⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v =
        ((kv⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v)) :
    M ∈ K1 N := mem_level1_iff.mpr ⟨
  fun i j ↦ mem_integralAdeles.mpr fun v ↦ by
    obtain ⟨_, kv, hkv, _, heq, _⟩ := hpt v
    rw [heq]; exact mem_integralAdeles.mp ((mem_level1_iff.mp hkv).1 i j) v,
  fun i j ↦ mem_integralAdeles.mpr fun v ↦ by
    obtain ⟨_, kv, hkv, _, _, heq⟩ := hpt v
    rw [heq]; exact mem_integralAdeles.mp ((mem_level1_iff.mp hkv).2.1 i j) v,
  (mem_completedIdeal_iff_forall_val.mpr fun v ↦ by
    obtain ⟨_, kv, hkv, hle, heq, _⟩ := hpt v
    change Valued.v ((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 v) ≤ _; rw [heq]
    exact (mem_completedIdeal_iff_forall_val.mp (mem_level1_iff.mp hkv).2.2.1 v).trans
      (WithZero.exp_le_exp.mpr (Int.neg_le_neg hle))),
  (mem_completedIdeal_iff_forall_val.mpr fun v ↦ by
    obtain ⟨_, kv, hkv, hle, heq, _⟩ := hpt v
    change Valued.v ((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 v - 1) ≤ _; rw [heq]
    exact (mem_completedIdeal_iff_forall_val.mp (mem_level1_iff.mp hkv).2.2.2 v).trans
      (WithZero.exp_le_exp.mpr (Int.neg_le_neg hle)))⟩

omit [NumberField.IsTotallyReal F] in
lemma mul_apply_eq_at {A B A' B' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    {v : HeightOneSpectrum (𝓞 F)}
    (hA : ∀ i j, A i j v = A' i j v) (hB : ∀ i j, B i j v = B' i j v) (i j : Fin 2) :
    (A * B) i j v = (A' * B') i j v := by
  change (∑ k : Fin 2, A i k * B k j) v = (∑ k : Fin 2, A' i k * B' k j) v
  simp only [Fin.sum_univ_two, FiniteAdeleRing.add_apply, FiniteAdeleRing.mul_apply, hA, hB]

omit [NumberField.IsTotallyReal F] in
lemma conj_apply_eq_at {d s s' : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} {v : HeightOneSpectrum (𝓞 F)}
    (hd : ∀ i j, (d : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v =
      (1 : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v)
    (hdinv : ∀ i j, ((d⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v =
      (1 : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v)
    (hs : ∀ i j, (s : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v =
      (s' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v) (i j : Fin 2) :
    ((d⁻¹ * s * d : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v =
      (s' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v := by
  simp only [Units.val_mul]; exact (mul_apply_eq_at (mul_apply_eq_at hdinv hs) hd i j).trans (by simp)

omit [NumberField.IsTotallyReal F] in
lemma loc_mul_eq_one (𝔭 : HeightOneSpectrum (𝓞 F)) {A B : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    (h : A * B = 1) :
    Matrix.of (fun i j ↦ ((A : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j 𝔭 : New.LocField 𝔭)) *
      Matrix.of (fun i j ↦ ((B : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j 𝔭 : New.LocField 𝔭)) = 1 :=
  Matrix.ext fun i j ↦ by
    rw [Matrix.mul_apply, Fin.sum_univ_two]; dsimp only [Matrix.of_apply]
    have hmul : (∑ k : Fin 2, (A : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i k *
        (B : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) k j) =
        (1 : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j := by
      rw [← Matrix.mul_apply, ← Units.val_mul, h, Units.val_one]
    rw [Fin.sum_univ_two] at hmul
    have hloc : ((A : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i 0 𝔭 : New.LocField 𝔭) *
          ((B : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 j 𝔭 : New.LocField 𝔭) +
        ((A : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i 1 𝔭 : New.LocField 𝔭) *
          ((B : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 j 𝔭 : New.LocField 𝔭) =
        ((1 : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j 𝔭 : New.LocField 𝔭) := by
      simpa [FiniteAdeleRing.add_apply, FiniteAdeleRing.mul_apply] using
        congrArg (fun x : 𝔸ᶠ[𝓞 F, F] ↦ (x 𝔭 : New.LocField 𝔭)) hmul
    exact hloc.trans (by fin_cases i <;> fin_cases j <;> simp)

def singlePlaceRep (𝔭 : HeightOneSpectrum (𝓞 F)) (u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    GL (Fin 2) 𝔸ᶠ[𝓞 F, F] :=
  singlePlaceGL 𝔭 ⟨Matrix.of fun i j ↦ ((u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j 𝔭 : New.LocField 𝔭),
    Matrix.of fun i j ↦ (((u⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j 𝔭 : New.LocField 𝔭),
    loc_mul_eq_one 𝔭 (mul_inv_cancel u), loc_mul_eq_one 𝔭 (inv_mul_cancel u)⟩

omit [NumberField.IsTotallyReal F] in
lemma singlePlaceRep_at (𝔭 : HeightOneSpectrum (𝓞 F)) (u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    ((∀ i j, ((singlePlaceRep 𝔭 u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j 𝔭 =
        (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j 𝔭) ∧
     (∀ i j, (((singlePlaceRep 𝔭 u)⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j 𝔭 =
        ((u⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j 𝔭)) ∧
    (∀ {v}, v ≠ 𝔭 →
      (∀ i j, ((singlePlaceRep 𝔭 u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v =
        (1 : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v) ∧
      (∀ i j, (((singlePlaceRep 𝔭 u)⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v =
        (1 : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v)) := by
  classical
  refine ⟨⟨fun i j ↦ ?_, fun i j ↦ ?_⟩, fun {v} hv ↦ ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩⟩
  · change (if h : 𝔭 = 𝔭 then _ else _) = _; simp [↓reduceDIte]
  · rw [singlePlaceRep, ← map_inv (singlePlaceGL 𝔭)]
    change (if h : 𝔭 = 𝔭 then _ else _) = _; simp [↓reduceDIte]
  · change (if h : v = 𝔭 then _ else _) = _; rw [dite_eq_right hv]; fin_cases i <;> fin_cases j <;> simp
  · rw [singlePlaceRep, ← map_inv (singlePlaceGL 𝔭)]
    change (if h : v = 𝔭 then _ else _) = _; rw [dite_eq_right hv]; fin_cases i <;> fin_cases j <;> simp

omit [NumberField.IsTotallyReal F] in
lemma diagGL_inv (a : 𝔸ᶠ[𝓞 F, F]ˣ) : (diagGL a 1)⁻¹ = diagGL a⁻¹ 1 :=
  inv_eq_of_mul_eq_one_left <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [diagGL, Matrix.mul_apply, Fin.sum_univ_two]

omit [NumberField.IsTotallyReal F] in
lemma diag_unif_apply_ne (𝔭 : HeightOneSpectrum (𝓞 F)) {v : HeightOneSpectrum (𝓞 F)} (hv : v ≠ 𝔭) :
    let ϖ := primeUniformizer (primeIdeal0 𝔭) 𝔭.isPrime
    (∀ i j, (diagGL ϖ 1 : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v = (1 : Matrix _ _ 𝔸ᶠ[𝓞 F, F]) i j v) ∧
    (∀ i j, ((diagGL ϖ 1)⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v = (1 : Matrix _ _ 𝔸ᶠ[𝓞 F, F]) i j v) := by
  intro ϖ
  have h1 : (ϖ : 𝔸ᶠ[𝓞 F, F]) v = 1 :=
    primeUniformizer_apply_ne (primeIdeal0 𝔭) 𝔭.isPrime fun h ↦
      hv (HeightOneSpectrum.ext (by simpa [primePlace] using congrArg HeightOneSpectrum.asIdeal h))
  have h2 : ((ϖ⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v = 1 := by
    have hm : ((ϖ⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v * (ϖ : 𝔸ᶠ[𝓞 F, F]) v = 1 := by
      rw [← FiniteAdeleRing.mul_apply, Units.inv_mul, FiniteAdeleRing.one_apply]
    rwa [h1, mul_one] at hm
  exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [diagGL, TauCeti.diagGL_apply, h1],
    fun i j ↦ by rw [diagGL_inv]; fin_cases i <;> fin_cases j <;> simp [diagGL, TauCeti.diagGL_apply, h2]⟩

omit [NumberField.IsTotallyReal F] in
lemma commute_of_disjoint_places {v₁ v₂ : HeightOneSpectrum (𝓞 F)} (hne : v₁ ≠ v₂)
    {g₁ g₂ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    (h₁ : ∀ i j (v : HeightOneSpectrum (𝓞 F)), v ≠ v₁ →
      (g₁ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v = (1 : Matrix _ _ 𝔸ᶠ[𝓞 F, F]) i j v)
    (h₂ : ∀ i j (v : HeightOneSpectrum (𝓞 F)), v ≠ v₂ →
      (g₂ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v = (1 : Matrix _ _ 𝔸ᶠ[𝓞 F, F]) i j v) :
    g₁ * g₂ = g₂ * g₁ := by
  apply Units.ext; apply Matrix.ext; intro i j; apply Subtype.ext; funext v
  change (∑ k : Fin 2, (g₁ : Matrix _ _ 𝔸ᶠ[𝓞 F, F]) i k * (g₂ : Matrix _ _ 𝔸ᶠ[𝓞 F, F]) k j) v =
    (∑ k : Fin 2, (g₂ : Matrix _ _ 𝔸ᶠ[𝓞 F, F]) i k * (g₁ : Matrix _ _ 𝔸ᶠ[𝓞 F, F]) k j) v
  simp only [Fin.sum_univ_two, FiniteAdeleRing.add_apply, FiniteAdeleRing.mul_apply]
  by_cases hv₁ : v = v₁
  · fin_cases i <;> fin_cases j <;> simp [h₂ _ _ v (hv₁ ▸ hne)]
  · fin_cases i <;> fin_cases j <;> simp [h₁ _ _ v hv₁]

lemma rightTranslate_levelLower_eq {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} (𝔭 : HeightOneSpectrum (𝓞 F))
    {f : AdelicFn F} (hf : f ∈ invariantSubmodule (K1 𝔫)) {r s : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    (hrs : r⁻¹ * s ∈ (K1 𝔫).map
      (MulAut.conj (diagGL (primeUniformizer (primeIdeal0 𝔭) 𝔭.isPrime) 1)).toMonoidHom) :
    rightTranslate s (levelLower k 𝔭 f) = rightTranslate r (levelLower k 𝔭 f) := by
  let d := diagGL (primeUniformizer (primeIdeal0 𝔭) 𝔭.isPrime) 1
  rcases Subgroup.mem_map.mp hrs with ⟨k₁, hk₁, hk₁_eq⟩; ext z x
  have hs : s = r * (d * k₁ * d⁻¹) := by have : d * k₁ * d⁻¹ = r⁻¹ * s := hk₁_eq; rw [this]; group
  change _ * f z (x * s * d) = _ * f z (x * r * d)
  rw [hs, show x * (r * (d * k₁ * d⁻¹)) * d = (x * r * d) * k₁ by group,
    mem_invariantSubmodule_iff.mp hf k₁ hk₁]

omit [NumberField.IsTotallyReal F] in
lemma singlePlaceRep_mem_K1_mul {𝔫 𝔡 : (Ideal (𝓞 F))⁰} {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hndvd : ¬ 𝔭.asIdeal ∣ 𝔡.1) {u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hu : u ∈ K1 𝔫) :
    singlePlaceRep 𝔭 u ∈ K1 (𝔫 * 𝔡) :=
  mem_K1_of_pointwise fun v ↦ by
    by_cases hv : v = 𝔭
    · subst hv; exact ⟨𝔫, u, hu, by rw [count_mul_ideal0, count_eq_zero_of_not_dvd hndvd, add_zero],
        (singlePlaceRep_at v u).1.1, (singlePlaceRep_at v u).1.2⟩
    · exact ⟨𝔫 * 𝔡, 1, (K1 (𝔫 * 𝔡)).one_mem, le_rfl,
        ((singlePlaceRep_at 𝔭 u).2 hv).1, ((singlePlaceRep_at 𝔭 u).2 hv).2⟩

omit [NumberField.IsTotallyReal F] in
lemma singlePlaceRep_inv_mul_mem_descentSubgroup {𝔫 : (Ideal (𝓞 F))⁰}
    {𝔭 : HeightOneSpectrum (𝓞 F)} (hdiv : 𝔭.asIdeal ∣ 𝔫.1) {u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    (hu : u ∈ K1 (idealDiv 𝔫 (primeIdeal0 𝔭))) :
    let d := diagGL (primeUniformizer (primeIdeal0 𝔭) 𝔭.isPrime) 1
    (singlePlaceRep 𝔭 u)⁻¹ * u ∈ (K1 𝔫).map (MulAut.conj d).toMonoidHom := by
  intro d
  refine Subgroup.mem_map.mpr
    ⟨d⁻¹ * ((singlePlaceRep 𝔭 u)⁻¹ * u) * d, mem_K1_of_pointwise fun v ↦ ?_,
      by simp [MulAut.conj_apply]; group⟩
  by_cases hv : v = 𝔭
  · subst hv
    have h1 : ∀ i j, (((singlePlaceRep v u)⁻¹ * u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
        Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v = (1 : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v :=
      fun i j ↦ by
        rw [Units.val_mul]
        exact (mul_apply_eq_at (singlePlaceRep_at v u).1.2 (fun _ _ ↦ rfl) i j).trans
          (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])
    have h2 : ∀ i j, ((u⁻¹ * singlePlaceRep v u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
        Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v = (1 : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v :=
      fun i j ↦ by
        rw [Units.val_mul]
        exact (mul_apply_eq_at (fun _ _ ↦ rfl) (singlePlaceRep_at v u).1.1 i j).trans
          (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])
    exact ⟨𝔫, 1, (K1 𝔫).one_mem, le_rfl,
      fun i j ↦ by
        simp only [Units.val_mul]
        exact (mul_apply_eq_at (mul_apply_eq_at (fun _ _ ↦ rfl) h1) (fun _ _ ↦ rfl) i j).trans (by simp),
      fun i j ↦ by
        rw [show (d⁻¹ * ((singlePlaceRep v u)⁻¹ * u) * d)⁻¹ = d⁻¹ * (u⁻¹ * singlePlaceRep v u) * d by group]
        simp only [Units.val_mul]
        exact (mul_apply_eq_at (mul_apply_eq_at (fun _ _ ↦ rfl) h2) (fun _ _ ↦ rfl) i j).trans (by simp)⟩
  · obtain ⟨hd, hdinv⟩ := diag_unif_apply_ne 𝔭 hv
    refine ⟨idealDiv 𝔫 (primeIdeal0 𝔭), u, hu,
      by conv_lhs => rw [idealDiv_spec (𝔪 := 𝔫) (𝔮 := primeIdeal0 𝔭) hdiv]
         rw [count_mul_ideal0, count_eq_zero_of_not_dvd (not_dvd_of_ne hv), zero_add],
      conj_apply_eq_at hd hdinv fun i j ↦ by
        rw [Units.val_mul]
        exact (mul_apply_eq_at ((singlePlaceRep_at 𝔭 u).2 hv).2 (fun _ _ ↦ rfl) i j).trans (by simp),
      fun i j ↦ by
        rw [show (d⁻¹ * ((singlePlaceRep 𝔭 u)⁻¹ * u) * d)⁻¹ = d⁻¹ * (u⁻¹ * singlePlaceRep 𝔭 u) * d by group]
        exact conj_apply_eq_at hd hdinv (fun a b ↦ by
          rw [Units.val_mul]
          exact (mul_apply_eq_at (fun _ _ ↦ rfl) ((singlePlaceRep_at 𝔭 u).2 hv).1 a b).trans (by simp)) i j⟩

omit [NumberField.IsTotallyReal F] in
lemma descentTrace_apply (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) (𝔭 : HeightOneSpectrum (𝓞 F))
    [Fintype (K1 (F := F) (idealDiv 𝔫 (primeIdeal0 𝔭)) ⧸ descentSubgroup 𝔫 𝔭)] (f : AdelicFn F) :
    descentTrace k 𝔫 𝔭 f = ∑ v : K1 (F := F) (idealDiv 𝔫 (primeIdeal0 𝔭)) ⧸ descentSubgroup 𝔫 𝔭,
      rightTranslate (v.out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (levelLower k 𝔭 f) := by
  rw [descentTrace, finsum_eq_sum_of_fintype, LinearMap.sum_apply]; rfl

/-! ### Finiteness and cusp-form preservation -/

omit [NumberField.IsTotallyReal F] in
theorem finite_descentQuotient (𝔫 : (Ideal (𝓞 F))⁰) (𝔭 : HeightOneSpectrum (𝓞 F)) :
    Finite (K1 (F := F) (idealDiv 𝔫 (primeIdeal0 𝔭)) ⧸ descentSubgroup 𝔫 𝔭) := by
  let d := diagGL (primeUniformizer (primeIdeal0 𝔭) 𝔭.isPrime) 1
  have hopen : IsOpen (((K1 (F := F) 𝔫).map (MulAut.conj d).toMonoidHom :
      Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) := by
    have hset : (((K1 (F := F) 𝔫).map (MulAut.conj d).toMonoidHom :
        Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) =
        (fun x ↦ d⁻¹ * x * d) ⁻¹' (K1 𝔫 : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) := by
      ext x; simp only [SetLike.mem_coe, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
        MulAut.conj_apply, Set.mem_preimage]
      exact ⟨fun ⟨y, hy, hxy⟩ ↦ by rwa [← hxy, show d⁻¹ * (d * y * d⁻¹) * d = y by group],
        fun hx ↦ ⟨d⁻¹ * x * d, hx, by group⟩⟩
    rw [hset]
    exact (isOpen_level1 F (ne_zero_ideal0 𝔫)).preimage
      ((continuous_const.mul continuous_id).mul continuous_const)
  have : DiscreteTopology (K1 (F := F) (idealDiv 𝔫 (primeIdeal0 𝔭)) ⧸ descentSubgroup 𝔫 𝔭) :=
    QuotientGroup.discreteTopology (hopen.preimage continuous_subtypeVal)
  have : ∀ v : HeightOneSpectrum (𝓞 F), Finite (𝓞 F ⧸ v.asIdeal) :=
    fun v ↦ Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  have : CompactSpace (K1 (F := F) (idealDiv 𝔫 (primeIdeal0 𝔭))) :=
    isCompact_iff_compactSpace.mp (isCompact_level1 F (idealDiv 𝔫 (primeIdeal0 𝔭)).1)
  exact Set.finite_univ_iff.mp <| by
    simpa [Set.image_univ, QuotientGroup.mk_surjective.range_eq] using
      (isCompact_univ.image QuotientGroup.continuous_mk).finite_of_discrete

omit [NumberField.IsTotallyReal F] in
theorem descentIndex_pos (𝔫 : (Ideal (𝓞 F))⁰) (𝔭 : HeightOneSpectrum (𝓞 F)) :
    0 < descentIndex (F := F) 𝔫 𝔭 := by
  have := finite_descentQuotient (F := F) 𝔫 𝔭; exact Nat.card_pos

theorem descentTrace_mem_CuspForms {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    (𝔭 : HeightOneSpectrum (𝓞 F)) {f : AdelicFn F} (hf : f ∈ CuspForms k (K1 𝔫)) :
    descentTrace k 𝔫 𝔭 f ∈ CuspForms k (K1 (idealDiv 𝔫 (primeIdeal0 𝔭))) := by
  let K' := K1 (F := F) (idealDiv 𝔫 (primeIdeal0 𝔭))
  let S := descentSubgroup (F := F) 𝔫 𝔭; let g := levelLower k 𝔭 f
  have := finite_descentQuotient (F := F) 𝔫 𝔭; let : Fintype (K' ⧸ S) := Fintype.ofFinite _
  have hsum := descentTrace_apply k 𝔫 𝔭 f
  have hg_aut : g ∈ automorphicSubmodule k := Submodule.smul_mem _ _
    (mem_automorphicSubmodule_iff.mpr fun γ hγ x ↦ by
      simpa [rightTranslate, mul_assoc] using mem_automorphicSubmodule_iff.mp hf.1.1.1.1 γ hγ (x * _))
  have hg_hol : g ∈ holomorphicSubmodule := Submodule.smul_mem _ _ fun x ↦ hf.1.1.2 (x * _)
  have hg_bdd : g ∈ boundedAtCuspsSubmodule := Submodule.smul_mem _ _ fun x ↦ hf.1.2 (x * _)
  have hg_zero : g ∈ zeroAtCuspsSubmodule := Submodule.smul_mem _ _ fun x ↦ hf.2 (x * _)
  have hinv : descentTrace k 𝔫 𝔭 f ∈ invariantSubmodule K' := by
    rw [mem_invariantSubmodule_iff]; intro u hu z x; rw [hsum]; simp only [Finset.sum_apply]
    refine Fintype.sum_equiv (MulAction.toPerm (⟨u, hu⟩ : K')) _ _ fun v ↦ ?_
    obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul S (⟨u, hu⟩ * v.out)
    have hmk : (QuotientGroup.mk (s := S) (⟨u, hu⟩ * v.out) : K' ⧸ S) = (⟨u, hu⟩ : K') • v := by
      change (⟨u, hu⟩ : K') • (QuotientGroup.mk (s := S) v.out : K' ⧸ S) = _
      rw [QuotientGroup.out_eq']
    rw [hmk] at hn
    have hrel : ((((⟨u, hu⟩ : K') • v).out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])⁻¹ *
        (u * (v.out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))) ∈
        (K1 𝔫).map (MulAut.conj (diagGL (primeUniformizer (primeIdeal0 𝔭) 𝔭.isPrime) 1)).toMonoidHom := by
      have hout : (((⟨u, hu⟩ : K') • v).out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
          u * (v.out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) * (n : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) := by
        simpa [Subgroup.coe_mul, mul_assoc] using
          congrArg (fun y : K' ↦ (y : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) hn
      have hn_inv : ((n : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])⁻¹) ∈
          (K1 𝔫).map (MulAut.conj (diagGL (primeUniformizer (primeIdeal0 𝔭) 𝔭.isPrime) 1)).toMonoidHom :=
        Subgroup.inv_mem _ n.2
      rw [hout, show (u * (v.out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) * (n : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))⁻¹ *
        (u * (v.out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) = ((n : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])⁻¹) by group]
      exact hn_inv
    simpa [rightTranslate, MulAction.toPerm_apply, mul_assoc] using
      congrFun (congrFun (rightTranslate_levelLower_eq (k := k) 𝔭 hf.1.1.1.2 hrel) z) x
  rw [hsum]
  exact ⟨⟨⟨⟨Submodule.sum_mem _ fun v _ ↦ mem_automorphicSubmodule_iff.mpr fun γ hγ x ↦ by
      simpa [rightTranslate, mul_assoc] using mem_automorphicSubmodule_iff.mp hg_aut γ hγ (x * _),
    hsum ▸ hinv⟩, Submodule.sum_mem _ fun v _ x ↦ hg_hol (x * _)⟩,
    Submodule.sum_mem _ fun v _ x ↦ hg_bdd (x * _)⟩,
    Submodule.sum_mem _ fun v _ x ↦ hg_zero (x * _)⟩

end Lib.HilbertModularForms
