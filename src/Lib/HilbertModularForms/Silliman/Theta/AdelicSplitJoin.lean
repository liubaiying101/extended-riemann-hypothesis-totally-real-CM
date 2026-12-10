module

public import Lib.HilbertModularForms.Silliman.Theta.AdelicTestFn
import Mathlib.Tactic.TypeStar
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Haar.DistribChar

/-!
# Splitting `𝔸ᶠ^8 ≅ 𝔸ᶠ^4 × 𝔸ᶠ^4` and `H^4`-Transport of Test Functions

Provides `dot4`, `split8`, `join8`, `toU` / `fromU` transport across `U_adelic_GL_A`, Fubini
and product integration formulas (`measurePreserving_join8`, `integral_muVec_pi_mul`), and
`𝔸ᶠˣ`-dilation / negation scaling for `muVec`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory Measure NumberField Set
open TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NNReal

namespace Lib.HilbertModularForms.Silliman.Theta

section SplitJoin

variable {α : Type*}

/-- Standard dot product on `Fin 4 → A`. -/
def dot4 {A : Type*} [CommRing A] (u v : Fin 4 → A) : A :=
  ∑ j : Fin 4, u j * v j

/-- Split `Fin 8 → α` into its first 4 and last 4 coordinates. -/
def split8 (x : Fin 8 → α) : (Fin 4 → α) × (Fin 4 → α) :=
  (fun j ↦ x (Fin.castAdd 4 j), fun j ↦ x (Fin.natAdd 4 j))

/-- Join two `Fin 4 → α` vectors into `Fin 8 → α`. -/
def join8 (u₁ u₂ : Fin 4 → α) : Fin 8 → α :=
  fun i ↦ if h : i.1 < 4 then u₁ ⟨i.1, h⟩ else u₂ ⟨i.1 - 4, by omega⟩

@[simp]
theorem split8_join8 (u₁ u₂ : Fin 4 → α) : split8 (join8 u₁ u₂) = (u₁, u₂) := by
  ext j
  · simp [split8, join8, Fin.castAdd]
  · simp [split8, join8, Fin.natAdd]

@[simp]
theorem join8_split8 (x : Fin 8 → α) : join8 (split8 x).1 (split8 x).2 = x := by
  ext i
  rcases lt_or_ge i.1 4 with hi | hi
  · simp [join8, split8, hi]
  · simp [join8, split8, not_lt.mpr hi]
    congr 1; exact Fin.ext (by simp; omega)

@[simp]
theorem join8_add [AddCommMonoid α] (u₁ u₂ v₁ v₂ : Fin 4 → α) :
    join8 u₁ u₂ + join8 v₁ v₂ = join8 (u₁ + v₁) (u₂ + v₂) := by
  ext i; rcases lt_or_ge i.1 4 with hi | hi <;> simp [join8, hi, not_lt.mpr]

@[simp]
theorem join8_neg [AddCommGroup α] (u₁ u₂ : Fin 4 → α) :
    -join8 u₁ u₂ = join8 (-u₁) (-u₂) := by
  ext i; rcases lt_or_ge i.1 4 with hi | hi <;> simp [join8, hi, not_lt.mpr]

@[simp]
theorem join8_smul {R : Type*} [SMul R α] (c : R) (u₁ u₂ : Fin 4 → α) :
    c • join8 u₁ u₂ = join8 (c • u₁) (c • u₂) := by
  ext i; rcases lt_or_ge i.1 4 with hi | hi <;> simp [join8, hi, not_lt.mpr]

end SplitJoin

section DotAndForms

variable {F : Type} [Field F] [NumberField F]

theorem dot4_add_left (u₁ u₂ v : Fin 4 → 𝔸ᶠ[𝓞 F, F]) :
    dot4 (u₁ + u₂) v = dot4 u₁ v + dot4 u₂ v := by
  simp [dot4, add_mul, Finset.sum_add_distrib]

theorem dot4_add_right (u v₁ v₂ : Fin 4 → 𝔸ᶠ[𝓞 F, F]) :
    dot4 u (v₁ + v₂) = dot4 u v₁ + dot4 u v₂ := by
  simp [dot4, mul_add, Finset.sum_add_distrib]

theorem dot4_smul_left (c : 𝔸ᶠ[𝓞 F, F]) (u v : Fin 4 → 𝔸ᶠ[𝓞 F, F]) :
    dot4 (c • u) v = c * dot4 u v := by
  simp [dot4, Finset.mul_sum, mul_assoc]

theorem dot4_smul_right (c : 𝔸ᶠ[𝓞 F, F]) (u v : Fin 4 → 𝔸ᶠ[𝓞 F, F]) :
    dot4 u (c • v) = c * dot4 u v := by
  simp [dot4, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

theorem dot4_comm (u v : Fin 4 → 𝔸ᶠ[𝓞 F, F]) : dot4 u v = dot4 v u := by
  simp [dot4, mul_comm]

theorem dot4_neg_left (u v : Fin 4 → 𝔸ᶠ[𝓞 F, F]) : dot4 (-u) v = -dot4 u v := by
  simp [dot4, Finset.sum_neg_distrib]

theorem dot4_neg_right (u v : Fin 4 → 𝔸ᶠ[𝓞 F, F]) : dot4 u (-v) = -dot4 u v := by
  simp [dot4, Finset.sum_neg_distrib]

theorem Q_E8_mulVec_U_join8 (u₁ u₂ : Fin 4 → 𝔸ᶠ[𝓞 F, F]) :
    Q_E8 ((U_adelic_GL_A (F := F)).val.mulVec (join8 u₁ u₂)) = dot4 u₁ u₂ := by
  rw [U_adelic_GL_A_quad]
  simp [dot4, Fin.sum_univ_four, join8]

theorem B_E8_mulVec_U_join8 (u₁ u₂ v₁ v₂ : Fin 4 → 𝔸ᶠ[𝓞 F, F]) :
    B_E8 ((U_adelic_GL_A (F := F)).val.mulVec (join8 u₁ u₂))
        ((U_adelic_GL_A (F := F)).val.mulVec (join8 v₁ v₂)) =
      dot4 u₁ v₂ + dot4 u₂ v₁ := by
  have hQ := Q_E8_add ((U_adelic_GL_A (F := F)).val.mulVec (join8 u₁ u₂))
    ((U_adelic_GL_A (F := F)).val.mulVec (join8 v₁ v₂))
  rw [← Matrix.mulVec_add, join8_add, Q_E8_mulVec_U_join8, Q_E8_mulVec_U_join8,
    Q_E8_mulVec_U_join8] at hQ
  have hdot : dot4 (u₁ + v₁) (u₂ + v₂) =
      dot4 u₁ u₂ + dot4 v₁ v₂ + (dot4 u₁ v₂ + dot4 u₂ v₁) := by
    rw [dot4_add_left, dot4_add_right, dot4_add_right, dot4_comm v₁ u₂]; ring
  rw [hdot] at hQ
  exact add_left_cancel hQ.symm

end DotAndForms

section Transport

variable {F : Type} [Field F] [NumberField F]

/-- Pull back a function on `Fin 8 → 𝔸ᶠ` to `H^4`-coordinates via `U_adelic_GL_A`. -/
def toU (Φ : (Fin 8 → 𝔸ᶠ[𝓞 F, F]) → ℂ) : (Fin 8 → 𝔸ᶠ[𝓞 F, F]) → ℂ :=
  fun x ↦ Φ ((U_adelic_GL_A (F := F)).val.mulVec x)

/-- Push a function in `H^4`-coordinates back via `(U_adelic_GL_A)⁻¹`. -/
def fromU (Ψ : (Fin 8 → 𝔸ᶠ[𝓞 F, F]) → ℂ) : (Fin 8 → 𝔸ᶠ[𝓞 F, F]) → ℂ :=
  fun x ↦ Ψ ((U_adelic_GL_A (F := F))⁻¹.val.mulVec x)

@[simp]
theorem fromU_toU (Φ : (Fin 8 → 𝔸ᶠ[𝓞 F, F]) → ℂ) : fromU (toU Φ) = Φ := by
  refine funext fun x ↦ ?_
  simp [fromU, toU, Matrix.mulVec_mulVec]

@[simp]
theorem toU_fromU (Ψ : (Fin 8 → 𝔸ᶠ[𝓞 F, F]) → ℂ) : toU (fromU Ψ) = Ψ := by
  refine funext fun x ↦ ?_
  simp [fromU, toU, Matrix.mulVec_mulVec]

theorem toU_mem_TestFn {Φ : (Fin 8 → 𝔸ᶠ[𝓞 F, F]) → ℂ} (hΦ : Φ ∈ TestFn F 8) :
    toU Φ ∈ TestFn F 8 :=
  TestFn_precomp_GL (U_adelic_GL_A (F := F)) hΦ

theorem fromU_mem_TestFn {Ψ : (Fin 8 → 𝔸ᶠ[𝓞 F, F]) → ℂ} (hΨ : Ψ ∈ TestFn F 8) :
    fromU Ψ ∈ TestFn F 8 :=
  TestFn_precomp_GL (U_adelic_GL_A (F := F))⁻¹ hΨ

theorem mul_split8_mem_TestFn {f₁ f₂ : (Fin 4 → 𝔸ᶠ[𝓞 F, F]) → ℂ}
    (hf₁ : f₁ ∈ TestFn F 4) (hf₂ : f₂ ∈ TestFn F 4) :
    (fun x : Fin 8 → 𝔸ᶠ[𝓞 F, F] ↦ f₁ (split8 x).1 * f₂ (split8 x).2) ∈ TestFn F 8 := by
  rw [mem_TestFn_iff] at hf₁ hf₂ ⊢
  have hs1 : Continuous (fun x : Fin 8 → 𝔸ᶠ[𝓞 F, F] ↦ (split8 x).1) := by
    dsimp [split8]; fun_prop
  have hs2 : Continuous (fun x : Fin 8 → 𝔸ᶠ[𝓞 F, F] ↦ (split8 x).2) := by
    dsimp [split8]; fun_prop
  refine ⟨(hf₁.1.comp_continuous hs1).mul (hf₂.1.comp_continuous hs2), ?_⟩
  let K : Set (Fin 8 → 𝔸ᶠ[𝓞 F, F]) := Set.univ.pi fun i : Fin 8 ↦
    if h : i.1 < 4 then (fun u : Fin 4 → 𝔸ᶠ[𝓞 F, F] ↦ u ⟨i.1, h⟩) '' tsupport f₁
    else (fun u : Fin 4 → 𝔸ᶠ[𝓞 F, F] ↦ u ⟨i.1 - 4, by omega⟩) '' tsupport f₂
  have hKc : IsCompact K := isCompact_univ_pi fun i ↦ by
    split_ifs with h
    · exact hf₁.2.isCompact.image (continuous_apply _)
    · exact hf₂.2.isCompact.image (continuous_apply _)
  refine HasCompactSupport.of_support_subset_isCompact hKc fun x hx ↦ ?_
  rw [Function.mem_support] at hx
  have h1 : (split8 x).1 ∈ tsupport f₁ :=
    subset_tsupport f₁ (Function.mem_support.mpr (left_ne_zero_of_mul hx))
  have h2 : (split8 x).2 ∈ tsupport f₂ :=
    subset_tsupport f₂ (Function.mem_support.mpr (right_ne_zero_of_mul hx))
  intro i _
  dsimp [K]
  split_ifs with hi
  · exact ⟨(split8 x).1, h1, rfl⟩
  · refine ⟨(split8 x).2, h2, ?_⟩
    exact congrArg x (Fin.ext (by simp [Fin.natAdd]; omega))

theorem join8_slice_mem_TestFn {Ψ : (Fin 8 → 𝔸ᶠ[𝓞 F, F]) → ℂ} (hΨ : Ψ ∈ TestFn F 8)
    (u₁ : Fin 4 → 𝔸ᶠ[𝓞 F, F]) :
    (fun u₂ : Fin 4 → 𝔸ᶠ[𝓞 F, F] ↦ Ψ (join8 u₁ u₂)) ∈ TestFn F 4 := by
  rw [mem_TestFn_iff] at hΨ ⊢
  have hcont : Continuous (fun u₂ : Fin 4 → 𝔸ᶠ[𝓞 F, F] ↦ join8 u₁ u₂) :=
    continuous_pi fun i ↦ by dsimp [join8]; split_ifs <;> fun_prop
  refine ⟨hΨ.1.comp_continuous hcont, ?_⟩
  let K : Set (Fin 4 → 𝔸ᶠ[𝓞 F, F]) := (fun x : Fin 8 → 𝔸ᶠ[𝓞 F, F] ↦ (split8 x).2) '' tsupport Ψ
  have hKc : IsCompact K := hΨ.2.isCompact.image (by dsimp [split8]; fun_prop)
  refine HasCompactSupport.of_support_subset_isCompact hKc fun u₂ hu₂ ↦ ?_
  refine ⟨join8 u₁ u₂, subset_tsupport Ψ hu₂, by simp⟩

end Transport

section MeasureFacts

variable {F : Type} [Field F] [NumberField F]

/-- Homeomorphism `join8 : (Fin 4 → 𝔸ᶠ) × (Fin 4 → 𝔸ᶠ) ≃ₜ+ (Fin 8 → 𝔸ᶠ)`. -/
def join8Homeomorph :
    ((Fin 4 → 𝔸ᶠ[𝓞 F, F]) × (Fin 4 → 𝔸ᶠ[𝓞 F, F])) ≃ₜ+ (Fin 8 → 𝔸ᶠ[𝓞 F, F]) where
  toFun p := join8 p.1 p.2
  invFun x := split8 x
  left_inv p := split8_join8 p.1 p.2
  right_inv x := join8_split8 x
  map_add' p q := (join8_add p.1 p.2 q.1 q.2).symm
  continuous_toFun := continuous_pi fun i ↦ by
    dsimp [join8]; split_ifs
    · exact (continuous_apply _).comp continuous_fst
    · exact (continuous_apply _).comp continuous_snd
  continuous_invFun := Continuous.prodMk
    (continuous_pi fun j ↦ continuous_apply _) (continuous_pi fun j ↦ continuous_apply _)

theorem measurePreserving_join8 :
    MeasurePreserving (fun p : (Fin 4 → 𝔸ᶠ[𝓞 F, F]) × (Fin 4 → 𝔸ᶠ[𝓞 F, F]) ↦ join8 p.1 p.2)
      ((muVec F 4).prod (muVec F 4)) (muVec F 8) := by
  let e := join8Homeomorph (F := F)
  have hm : Measurable e := e.continuous.measurable
  refine ⟨hm, ?_⟩
  let ν : Measure (Fin 8 → 𝔸ᶠ[𝓞 F, F]) := Measure.map e ((muVec F 4).prod (muVec F 4))
  have : ν.IsAddLeftInvariant := ⟨fun g ↦ by
    rw [show ν = Measure.map e ((muVec F 4).prod (muVec F 4)) from rfl,
      Measure.map_map (measurable_const_add g) hm]
    have hcomp : ((fun x ↦ g + x) ∘ e) = e ∘ (fun p ↦ e.symm g + p) :=
      funext fun p ↦ by simp [map_add]
    rw [hcomp, ← Measure.map_map hm (measurable_const_add (e.symm g)),
      map_add_left_eq_self ((muVec F 4).prod (muVec F 4)) (e.symm g)]⟩
  have : IsFiniteMeasureOnCompacts ν := ⟨fun K hK ↦ by
    rw [Measure.map_apply hm hK.measurableSet]
    exact (e.toHomeomorph.isCompact_preimage.mpr hK).measure_lt_top⟩
  have : ν.IsOpenPosMeasure := ⟨fun U hU hUne ↦ by
    rw [Measure.map_apply hm hU.measurableSet]
    exact (hU.preimage e.continuous).measure_ne_zero _ (hUne.preimage e.surjective)⟩
  have hHaar : ν.IsAddHaarMeasure := {}
  let O_8 : Set (Fin 8 → 𝔸ᶠ[𝓞 F, F]) :=
    Set.univ.pi fun _ ↦ (integralAdeles (𝓞 F) F : Set 𝔸ᶠ[𝓞 F, F])
  let O_4 : Set (Fin 4 → 𝔸ᶠ[𝓞 F, F]) :=
    Set.univ.pi fun _ ↦ (integralAdeles (𝓞 F) F : Set 𝔸ᶠ[𝓞 F, F])
  have he : ∀ p, e p = join8 p.1 p.2 := fun _ ↦ rfl
  have hpre : e ⁻¹' O_8 = O_4 ×ˢ O_4 := by
    refine Set.ext fun p ↦ ?_
    simp only [Set.mem_preimage, Set.mem_prod, O_8, O_4, Set.mem_pi, Set.mem_univ,
      forall_true_left, he]
    refine ⟨fun h ↦ ⟨fun j ↦ ?_, fun j ↦ ?_⟩, fun h i ↦ ?_⟩
    · simpa [join8] using h (Fin.castAdd 4 j)
    · have h4 : ¬ (Fin.natAdd 4 j).1 < 4 := by simp [Fin.natAdd]
      have hj := h (Fin.natAdd 4 j)
      simpa [join8, h4] using hj
    · dsimp [join8]; split_ifs
      · exact h.1 _
      · exact h.2 _
  have hO8_ms : MeasurableSet O_8 :=
    MeasurableSet.univ_pi fun _ ↦ (isClosed_integralAdeles (𝓞 F) F).measurableSet
  have hm_eq : ν O_8 = muVec F 8 O_8 := by
    rw [show ν = Measure.map e ((muVec F 4).prod (muVec F 4)) from rfl,
      Measure.map_apply hm hO8_ms, hpre, Measure.prod_prod]
    simp [O_4, O_8]
  exact isAddLeftInvariant_eq_of_apply_eq ν (muVec F 8)
    (by simp [O_8]) (by simp [O_8]) hm_eq

theorem integral_muVec_pi_mul :
    ∀ {n : ℕ} (f : Fin n → 𝔸ᶠ[𝓞 F, F] → ℂ),
      (∀ i, Integrable (f i) (finiteAdeleHaar F)) →
      (∫ x : Fin n → 𝔸ᶠ[𝓞 F, F], ∏ i : Fin n, f i (x i) ∂(muVec F n)) =
        ∏ i : Fin n, ∫ y : 𝔸ᶠ[𝓞 F, F], f i y ∂(finiteAdeleHaar F)
  | 0, f, _ => by
    simp [muVec, measureReal_def]
  | n + 1, f, hf => by
    have hmp := MeasureTheory.Measure.measurePreserving_finCons
      (finiteAdeleHaar F) (fun _ : Fin n ↦ finiteAdeleHaar F)
    have hpi : (Fin.cons (finiteAdeleHaar F) (fun _ : Fin n ↦ finiteAdeleHaar F)) =
        fun _ : Fin (n + 1) ↦ finiteAdeleHaar F := by
      funext i; refine Fin.cases rfl (fun _ ↦ rfl) i
    let h_homeo : (𝔸ᶠ[𝓞 F, F] × (Fin n → 𝔸ᶠ[𝓞 F, F])) ≃ₜ (Fin (n + 1) → 𝔸ᶠ[𝓞 F, F]) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun x ↦ (x 0, fun j ↦ x j.succ)
        left_inv := fun p ↦ by ext <;> simp
        right_inv := fun x ↦ by funext i; refine Fin.cases rfl (fun _ ↦ rfl) i
        continuous_toFun := continuous_pi fun i ↦ Fin.cases continuous_fst (fun j ↦
          (continuous_apply j).comp continuous_snd) i
        continuous_invFun := (continuous_apply 0).prodMk
          (continuous_pi fun j ↦ continuous_apply j.succ) }
    rw [show muVec F (n + 1) = Measure.pi (Fin.cons (finiteAdeleHaar F)
        (fun _ : Fin n ↦ finiteAdeleHaar F)) by simp [muVec, hpi]]
    rw [← hmp.integral_comp h_homeo.measurableEmbedding]
    have hint : ∫ p : 𝔸ᶠ[𝓞 F, F] × (Fin n → 𝔸ᶠ[𝓞 F, F]),
          (∏ i : Fin (n + 1), f i (Fin.cons (α := fun _ ↦ 𝔸ᶠ[𝓞 F, F]) p.1 p.2 i))
          ∂((finiteAdeleHaar F).prod (muVec F n)) =
        ∫ p : 𝔸ᶠ[𝓞 F, F] × (Fin n → 𝔸ᶠ[𝓞 F, F]),
          f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j)
          ∂((finiteAdeleHaar F).prod (muVec F n)) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
      simp [Fin.prod_univ_succ]
    change ∫ p : 𝔸ᶠ[𝓞 F, F] × (Fin n → 𝔸ᶠ[𝓞 F, F]),
          (∏ i : Fin (n + 1), f i (Fin.cons (α := fun _ ↦ 𝔸ᶠ[𝓞 F, F]) p.1 p.2 i))
          ∂((finiteAdeleHaar F).prod (muVec F n)) =
        ∏ i : Fin (n + 1), ∫ y : 𝔸ᶠ[𝓞 F, F], f i y ∂(finiteAdeleHaar F)
    rw [hint, integral_prod_mul (f := f 0)
        (g := fun w : Fin n → 𝔸ᶠ[𝓞 F, F] ↦ ∏ j : Fin n, f j.succ (w j)),
      Fin.prod_univ_succ, integral_muVec_pi_mul (fun j ↦ f j.succ) (fun j ↦ hf j.succ)]

theorem map_muVec_smul (a : 𝔸ᶠ[𝓞 F, F]ˣ) (n : ℕ) :
    (muVec F n).map (fun x : Fin n → 𝔸ᶠ[𝓞 F, F] ↦ (a : 𝔸ᶠ[𝓞 F, F]) • x) =
      (((distribHaarChar 𝔸ᶠ[𝓞 F, F] a)⁻¹ : ℝ≥0) ^ n) • muVec F n := by
  let e : (Fin n → 𝔸ᶠ[𝓞 F, F]) ≃ₜ+ (Fin n → 𝔸ᶠ[𝓞 F, F]) :=
    { toFun := fun x ↦ (a : 𝔸ᶠ[𝓞 F, F]) • x
      invFun := fun x ↦ ((a⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) • x
      left_inv := fun x ↦ by simp [smul_smul]
      right_inv := fun x ↦ by simp [smul_smul]
      map_add' := fun x y ↦ smul_add _ x y
      continuous_toFun := continuous_const_smul (a : 𝔸ᶠ[𝓞 F, F])
      continuous_invFun := continuous_const_smul ((a⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) }
  have hm : Measurable e := e.continuous.measurable
  let ν : Measure (Fin n → 𝔸ᶠ[𝓞 F, F]) := Measure.map e (muVec F n)
  have hHaar : ν.IsAddHaarMeasure := e.isAddHaarMeasure_map (muVec F n)
  let c : ℝ≥0 := ((distribHaarChar 𝔸ᶠ[𝓞 F, F] a)⁻¹ : ℝ≥0) ^ n
  have hc_pos : 0 < c := pow_pos (inv_pos.mpr (distribHaarChar_pos (A := 𝔸ᶠ[𝓞 F, F]))) n
  let cE : ENNReal := (c : ENNReal)
  have hcE0 : cE ≠ 0 := ENNReal.coe_ne_zero.mpr hc_pos.ne'
  have hcEt : cE ≠ ⊤ := ENNReal.coe_ne_top
  have hHaar2 : (cE • muVec F n).IsAddHaarMeasure := by
    have : (cE • muVec F n).IsAddLeftInvariant := ⟨fun g ↦ by
      refine Measure.ext fun s hs ↦ ?_
      rw [Measure.map_apply (measurable_const_add g) hs, smul_apply, smul_apply,
        ← Measure.map_apply (measurable_const_add g) hs, map_add_left_eq_self]⟩
    have : IsFiniteMeasureOnCompacts (cE • muVec F n) := ⟨fun K hK ↦ by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top hcEt.lt_top hK.measure_lt_top⟩
    have : (cE • muVec F n).IsOpenPosMeasure := ⟨fun U hU hUne ↦ by
      rw [smul_apply, smul_eq_mul]
      exact mul_ne_zero hcE0 (hU.measure_ne_zero _ hUne)⟩
    exact {}
  let O_n : Set (Fin n → 𝔸ᶠ[𝓞 F, F]) :=
    Set.univ.pi fun _ ↦ (integralAdeles (𝓞 F) F : Set 𝔸ᶠ[𝓞 F, F])
  let S_1 : Set 𝔸ᶠ[𝓞 F, F] :=
    (fun y : 𝔸ᶠ[𝓞 F, F] ↦ a • y) ⁻¹' (integralAdeles (𝓞 F) F : Set 𝔸ᶠ[𝓞 F, F])
  have hS1 : finiteAdeleHaar F S_1 = ((distribHaarChar 𝔸ᶠ[𝓞 F, F] a)⁻¹ : ℝ≥0) := by
    rw [← Measure.map_apply (continuous_const_smul a).measurable
        (isClosed_integralAdeles (𝓞 F) F).measurableSet,
      map_smul_eq_inv_distribHaarChar_smul (finiteAdeleHaar F) a,
      smul_apply, finiteAdeleHaar_integralAdeles]
    simp [ENNReal.smul_def]
  have hpre : e ⁻¹' O_n = Set.univ.pi fun _ ↦ S_1 := by
    ext x; simp [e, O_n, S_1, Units.smul_def]
  have hOn_ms : MeasurableSet O_n :=
    MeasurableSet.univ_pi fun _ ↦ (isClosed_integralAdeles (𝓞 F) F).measurableSet
  have hm_eq : ν O_n = (cE • muVec F n) O_n := by
    rw [show ν = Measure.map e (muVec F n) from rfl, Measure.map_apply hm hOn_ms, hpre,
      show muVec F n = Measure.pi fun _ ↦ finiteAdeleHaar F from rfl, Measure.pi_pi,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, hS1, smul_apply,
      show (Measure.pi fun _ ↦ finiteAdeleHaar F) O_n = 1 by simp [O_n], smul_eq_mul, mul_one]
    simp [cE, c, ENNReal.coe_pow]
  have hO_mu : muVec F n O_n = 1 := by simp [O_n]
  have h_eq := isAddLeftInvariant_eq_of_apply_eq ν (cE • muVec F n)
    (by simpa [smul_apply, hO_mu] using hcE0) (by simpa [smul_apply, hO_mu] using hcEt) hm_eq
  refine Measure.ext fun s _ ↦ ?_
  have hs_eq := congrArg (fun μ : Measure (Fin n → 𝔸ᶠ[𝓞 F, F]) ↦ μ s) h_eq
  change (Measure.map (fun x : Fin n → 𝔸ᶠ[𝓞 F, F] ↦ (a : 𝔸ᶠ[𝓞 F, F]) • x) (muVec F n)) s =
      (cE • muVec F n) s at hs_eq
  rw [hs_eq, smul_apply, smul_apply, smul_eq_mul, ENNReal.smul_def, smul_eq_mul]

theorem integral_muVec_comp_smul (a : 𝔸ᶠ[𝓞 F, F]ˣ) (n : ℕ)
    (g : (Fin n → 𝔸ᶠ[𝓞 F, F]) → ℂ) :
    (∫ x : Fin n → 𝔸ᶠ[𝓞 F, F], g ((a : 𝔸ᶠ[𝓞 F, F]) • x) ∂(muVec F n)) =
      (((distribHaarChar 𝔸ᶠ[𝓞 F, F] a : ℝ)⁻¹ ^ n) : ℝ) •
        ∫ x : Fin n → 𝔸ᶠ[𝓞 F, F], g x ∂(muVec F n) := by
  let e : (Fin n → 𝔸ᶠ[𝓞 F, F]) ≃ₜ (Fin n → 𝔸ᶠ[𝓞 F, F]) :=
    { toFun := fun x ↦ (a : 𝔸ᶠ[𝓞 F, F]) • x
      invFun := fun x ↦ ((a⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) • x
      left_inv := fun x ↦ by simp [smul_smul]
      right_inv := fun x ↦ by simp [smul_smul]
      continuous_toFun := continuous_const_smul (a : 𝔸ᶠ[𝓞 F, F])
      continuous_invFun := continuous_const_smul ((a⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) }
  rw [show (fun x ↦ g ((a : 𝔸ᶠ[𝓞 F, F]) • x)) = fun x ↦ g (e x) from rfl,
    (e.measurableEmbedding.integral_map g).symm,
    show Measure.map e (muVec F n) =
      (((distribHaarChar 𝔸ᶠ[𝓞 F, F] a)⁻¹ : ℝ≥0) ^ n) • muVec F n from map_muVec_smul a n,
    MeasureTheory.integral_smul_nnreal_measure]
  simp only [NNReal.smul_def, NNReal.coe_pow, NNReal.coe_inv]

theorem distribHaarChar_neg_one (n : ℕ) (g : (Fin n → 𝔸ᶠ[𝓞 F, F]) → ℂ) :
    (∫ x : Fin n → 𝔸ᶠ[𝓞 F, F], g (-x) ∂(muVec F n)) =
      ∫ x : Fin n → 𝔸ᶠ[𝓞 F, F], g x ∂(muVec F n) := by
  have hsq : ((distribHaarChar 𝔸ᶠ[𝓞 F, F] (-1 : 𝔸ᶠ[𝓞 F, F]ˣ) : ℝ)) ^ 2 = 1 := by
    exact_mod_cast (by rw [← map_pow, neg_one_sq, map_one] :
      distribHaarChar 𝔸ᶠ[𝓞 F, F] (-1 : 𝔸ᶠ[𝓞 F, F]ˣ) ^ 2 = 1)
  have hc : (distribHaarChar 𝔸ᶠ[𝓞 F, F] (-1 : 𝔸ᶠ[𝓞 F, F]ˣ) : ℝ) = 1 := by
    nlinarith [NNReal.coe_nonneg (distribHaarChar 𝔸ᶠ[𝓞 F, F] (-1 : 𝔸ᶠ[𝓞 F, F]ˣ))]
  simp_rw [show ∀ x : Fin n → 𝔸ᶠ[𝓞 F, F], -x = (((-1 : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) • x)
    from fun x ↦ by simp]
  rw [integral_muVec_comp_smul (-1 : 𝔸ᶠ[𝓞 F, F]ˣ) n g, hc, inv_one, one_pow, one_smul]

end MeasureFacts

end Lib.HilbertModularForms.Silliman.Theta
