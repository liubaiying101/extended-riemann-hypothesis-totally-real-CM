module

public import Lib.HilbertModularForms.Geometry.Engine.RMFormalQSeriesUniq
public import Lib.HilbertModularForms.Geometry.RMModuli.OddPolarization
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaWeylReciprocity
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaComplexGalLift
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import TauCeti.RingTheory.Coherent.Basic

/-!
# Affine-Borel Substitution on Formal `q`-Series (`BorelQSeries`)

Defines the upper-triangular affine matrix `borelMat s t hs = [[s, t], [0, 1]]` and the induced
substitution ring homomorphism `borelQSeriesHom : FormalQSeries F M ℂ →+* FormalQSeries F M' ℂ`
corresponding to `τ ↦ s τ + t`, together with:
- `borelQSeriesHom_constHom`
- `isConvergentQSeries_borelQSeriesHom`
- `mapFormalQSeries_borelQSeriesHom` (exact compatibility with `σ_ℂ : ℂ ≃+* ℂ`).
-/

@[expose] public section

noncomputable section

open Complex Filter IsDedekindDomain NumberField NumberField.InfinitePlace Submodule TauCeti
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped Classical Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp

section BorelQSeries

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField F] [NumberField.IsTotallyReal F] in
/-- Quotients of totally positive elements are totally positive. -/
lemma isTotallyPositive_div {a b : F} (ha : NumberField.IsTotallyPositive a)
    (hb : NumberField.IsTotallyPositive b) : NumberField.IsTotallyPositive (a / b) := by
  rw [div_eq_mul_inv]; exact ha.mul hb.inv

/-- Upper-triangular affine matrix `[[s, t], [0, 1]]` in `GL₂(F)`. -/
def borelMat (s t : F) (hs : s ≠ 0) : GL (Fin 2) F :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![s, t; 0, 1] (by simp [Matrix.det_fin_two, hs])

omit [NumberField F] [NumberField.IsTotallyReal F] in
lemma borelMat_coe (s t : F) (hs : s ≠ 0) :
    (borelMat s t hs : Matrix (Fin 2) (Fin 2) F) = !![s, t; 0, 1] := rfl

lemma borelMat_mem_GL2Plus {s : F} (hs : NumberField.IsTotallyPositive s) (t : F) :
    borelMat s t (ne_zero_of_isTotallyPositive hs) ∈ GL2Plus F := by
  rw [mem_GL2Plus_iff]; simpa [borelMat_coe, Matrix.det_fin_two] using hs

lemma borelMat_smul_coe {s : F} (hs : NumberField.IsTotallyPositive s) (t : F)
    (τ : HilbertHalfSpace F) (w : InfinitePlace F) :
    (((borelMat s t (ne_zero_of_isTotallyPositive hs) • τ) w : UpperHalfPlane) : ℂ) =
      (realEmb w s : ℂ) * (τ w : ℂ) + (realEmb w t : ℂ) := by
  have hdet : 0 < ((toGLReal w (borelMat s t (ne_zero_of_isTotallyPositive hs))).det : ℝ) :=
    toGLReal_det_pos (borelMat_mem_GL2Plus hs t) w
  rw [smul_apply, UpperHalfPlane.coe_smul_of_det_pos hdet]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom, toGLReal, borelMat_coe]

lemma eF_borelMat {s : F} (hs : NumberField.IsTotallyPositive s) (t : F) (ν : F)
    (τ : HilbertHalfSpace F) :
    eF ν (borelMat s t (ne_zero_of_isTotallyPositive hs) • τ) =
      Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w (ν * t) : ℂ)) *
        eF (s * ν) τ := by
  simp only [eF, borelMat_smul_coe hs t τ, ← Complex.exp_add]
  congr 1; rw [← mul_add]; congr 1; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [map_mul, Complex.ofReal_mul]; ring

/-- Scaled preimage in `PosSupport M` of `ν' ∈ PosSupport M'`. -/
def posSupportInv {s : F} (hs : NumberField.IsTotallyPositive s)
    {M M' : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (ν' : PosSupport M')
    (h : s⁻¹ * ν'.1 ∈ (M : FractionalIdeal (𝓞 F)⁰ F)) : PosSupport M :=
  ⟨s⁻¹ * ν'.1, h, ν'.2.2.elim (fun h0 ↦ Or.inl (by simp [h0])) (fun hp ↦ Or.inr (hs.inv.mul hp))⟩

/-- Scaled image in `PosSupport M'` of `ν ∈ PosSupport M`. -/
def posSupportMul {s : F} (hs : NumberField.IsTotallyPositive s)
    {M M' : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hMs : ∀ ν ∈ (M : FractionalIdeal (𝓞 F)⁰ F), s * ν ∈ (M' : FractionalIdeal (𝓞 F)⁰ F))
    (ν : PosSupport M) : PosSupport M' :=
  ⟨s * ν.1, hMs ν.1 ν.2.1, ν.2.2.elim (fun h0 ↦ Or.inl (by simp [h0])) (fun hp ↦ Or.inr (hs.mul hp))⟩

/-- Affine-Borel substitution `f(τ) ↦ f(s τ + t)` as a ring hom
`FormalQSeries F M ℂ →+* FormalQSeries F M' ℂ`. -/
def borelQSeriesHom {s : F} (hs : NumberField.IsTotallyPositive s) (t : F)
    {M M' : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hMs : ∀ ν ∈ (M : FractionalIdeal (𝓞 F)⁰ F), s * ν ∈ (M' : FractionalIdeal (𝓞 F)⁰ F)) :
    FormalQSeries F M ℂ →+* FormalQSeries F M' ℂ where
  toFun f :=
    { coeff := fun ν' ↦
        if h : s⁻¹ * ν'.1 ∈ (M : FractionalIdeal (𝓞 F)⁰ F) then
          f.coeff (posSupportInv hs ν' h) *
            Complex.exp (2 * Real.pi * Complex.I *
              ∑ w : InfinitePlace F, (realEmb w ((s⁻¹ * ν'.1) * t) : ℂ))
        else 0 }
  map_one' := by
    ext ν'
    change (if h : s⁻¹ * ν'.1 ∈ _ then _ else 0) = if ν' = PosSupport.zero M' then 1 else 0
    have hs0 : s ≠ 0 := ne_zero_of_isTotallyPositive hs
    by_cases h0 : ν' = PosSupport.zero M'
    · subst h0
      have hm : s⁻¹ * (PosSupport.zero M').1 ∈ (M : FractionalIdeal (𝓞 F)⁰ F) := by
        change s⁻¹ * 0 ∈ _; rw [mul_zero]; exact (M : FractionalIdeal (𝓞 F)⁰ F).zero_mem
      simp only [hm, ↓reduceDIte, ↓reduceIte]
      have hz : posSupportInv hs (PosSupport.zero M') hm = PosSupport.zero M :=
        Subtype.ext (by change s⁻¹ * 0 = 0; ring)
      rw [hz]; change (if PosSupport.zero M = PosSupport.zero M then (1 : ℂ) else 0) * _ = 1
      simp [PosSupport.zero]
    · simp only [h0, ↓reduceIte]; split_ifs with hm
      · have hne : posSupportInv hs ν' hm ≠ PosSupport.zero M := fun heq ↦
          h0 (Subtype.ext ((mul_eq_zero.mp (congrArg Subtype.val heq)).resolve_left (inv_ne_zero hs0)))
        change (if posSupportInv hs ν' hm = PosSupport.zero M then (1 : ℂ) else 0) * _ = 0
        simp [hne]
      · rfl
  map_zero' := by ext ν'; change (if h : _ then (0 : ℂ) * _ else 0) = 0; simp
  map_add' f g := by
    ext ν'
    change (if h : s⁻¹ * ν'.1 ∈ _ then (f.coeff _ + g.coeff _) * _ else 0) =
      (if h : s⁻¹ * ν'.1 ∈ _ then f.coeff _ * _ else 0) +
      (if h : s⁻¹ * ν'.1 ∈ _ then g.coeff _ * _ else 0)
    split_ifs <;> ring
  map_mul' f g := by
    ext ν'
    have hs0 : s ≠ 0 := ne_zero_of_isTotallyPositive hs
    let emb := posSupportMul hs hMs
    change (if h : s⁻¹ * ν'.1 ∈ (M : FractionalIdeal (𝓞 F)⁰ F) then
        (∑ p ∈ posPairs M (posSupportInv hs ν' h), f.coeff p.1 * g.coeff p.2) *
          Complex.exp (2 * Real.pi * Complex.I *
            ∑ w : InfinitePlace F, (realEmb w ((s⁻¹ * ν'.1) * t) : ℂ)) else 0) =
      ∑ p ∈ posPairs M' ν',
        (if h₁ : s⁻¹ * p.1.1 ∈ (M : FractionalIdeal (𝓞 F)⁰ F) then
          f.coeff (posSupportInv hs p.1 h₁) *
            Complex.exp (2 * Real.pi * Complex.I *
              ∑ w : InfinitePlace F, (realEmb w ((s⁻¹ * p.1.1) * t) : ℂ)) else 0) *
        (if h₂ : s⁻¹ * p.2.1 ∈ (M : FractionalIdeal (𝓞 F)⁰ F) then
          g.coeff (posSupportInv hs p.2 h₂) *
            Complex.exp (2 * Real.pi * Complex.I *
              ∑ w : InfinitePlace F, (realEmb w ((s⁻¹ * p.2.1) * t) : ℂ)) else 0)
    by_cases h : s⁻¹ * ν'.1 ∈ (M : FractionalIdeal (𝓞 F)⁰ F)
    · simp only [h, ↓reduceDIte]; rw [Finset.sum_mul]
      rw [← Finset.sum_filter_of_ne (p := fun p : PosSupport M' × PosSupport M' ↦
          s⁻¹ * p.1.1 ∈ (M : FractionalIdeal (𝓞 F)⁰ F) ∧
          s⁻¹ * p.2.1 ∈ (M : FractionalIdeal (𝓞 F)⁰ F)) (fun p _ hne ↦ by
        by_contra hnot; rw [not_and_or] at hnot
        rcases hnot with h1 | h2
        · exact hne (by simp [h1])
        · exact hne (by simp [h2]))]
      refine Finset.sum_bij (fun p _ ↦ (emb p.1, emb p.2)) ?_ ?_ ?_ ?_
      · intro p hp
        refine Finset.mem_filter.mpr ⟨FormalQSeries.mem_posPairs.mpr ?_, ?_, ?_⟩
        · have hsum : p.1.1 + p.2.1 = s⁻¹ * ν'.1 := FormalQSeries.mem_posPairs.mp hp
          change s * p.1.1 + s * p.2.1 = ν'.1
          rw [← mul_add, hsum, mul_inv_cancel_left₀ hs0]
        · change s⁻¹ * (s * p.1.1) ∈ _; rw [inv_mul_cancel_left₀ hs0]; exact p.1.2.1
        · change s⁻¹ * (s * p.2.1) ∈ _; rw [inv_mul_cancel_left₀ hs0]; exact p.2.2.1
      · intro p _ q _ heq
        have h1 : s * p.1.1 = s * q.1.1 := congrArg (fun x ↦ x.1.1) heq
        have h2 : s * p.2.1 = s * q.2.1 := congrArg (fun x ↦ x.2.1) heq
        exact Prod.ext (Subtype.ext (mul_left_cancel₀ hs0 h1)) (Subtype.ext (mul_left_cancel₀ hs0 h2))
      · intro p hp
        obtain ⟨hp_mem, h₁, h₂⟩ := Finset.mem_filter.mp hp
        refine ⟨(posSupportInv hs p.1 h₁, posSupportInv hs p.2 h₂), FormalQSeries.mem_posPairs.mpr ?_, ?_⟩
        · change s⁻¹ * p.1.1 + s⁻¹ * p.2.1 = s⁻¹ * ν'.1
          rw [← mul_add, FormalQSeries.mem_posPairs.mp hp_mem]
        · exact Prod.ext (Subtype.ext (by change s * (s⁻¹ * p.1.1) = p.1.1; exact mul_inv_cancel_left₀ hs0 _))
            (Subtype.ext (by change s * (s⁻¹ * p.2.1) = p.2.1; exact mul_inv_cancel_left₀ hs0 _))
      · intro p hp
        have h1 : s⁻¹ * (emb p.1).1 ∈ (M : FractionalIdeal (𝓞 F)⁰ F) := by
          change s⁻¹ * (s * p.1.1) ∈ _; rw [inv_mul_cancel_left₀ hs0]; exact p.1.2.1
        have h2 : s⁻¹ * (emb p.2).1 ∈ (M : FractionalIdeal (𝓞 F)⁰ F) := by
          change s⁻¹ * (s * p.2.1) ∈ _; rw [inv_mul_cancel_left₀ hs0]; exact p.2.2.1
        simp only [h1, h2, ↓reduceDIte]
        have he1 : posSupportInv hs (emb p.1) h1 = p.1 :=
          Subtype.ext (by change s⁻¹ * (s * p.1.1) = p.1.1; exact inv_mul_cancel_left₀ hs0 _)
        have he2 : posSupportInv hs (emb p.2) h2 = p.2 :=
          Subtype.ext (by change s⁻¹ * (s * p.2.1) = p.2.1; exact inv_mul_cancel_left₀ hs0 _)
        rw [he1, he2]
        have hsum : p.1.1 + p.2.1 = s⁻¹ * ν'.1 := FormalQSeries.mem_posPairs.mp hp
        have hexp : Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w ((s⁻¹ * ν'.1) * t) : ℂ)) =
            Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w (s⁻¹ * (emb p.1).1 * t) : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w (s⁻¹ * (emb p.2).1 * t) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; rw [← mul_add]; congr 1; rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          change (realEmb w ((s⁻¹ * ν'.1) * t) : ℂ) =
            (realEmb w (s⁻¹ * (s * p.1.1) * t) : ℂ) + (realEmb w (s⁻¹ * (s * p.2.1) * t) : ℂ)
          rw [inv_mul_cancel_left₀ hs0, inv_mul_cancel_left₀ hs0, ← hsum, add_mul, map_add, Complex.ofReal_add]
        rw [hexp]; ring
    · simp only [h, ↓reduceDIte]; symm
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      by_cases h₁ : s⁻¹ * p.1.1 ∈ (M : FractionalIdeal (𝓞 F)⁰ F)
      · by_cases h₂ : s⁻¹ * p.2.1 ∈ (M : FractionalIdeal (𝓞 F)⁰ F)
        · exfalso; apply h
          rw [← FormalQSeries.mem_posPairs.mp hp, mul_add]
          exact Submodule.add_mem _ h₁ h₂
        · simp [h₂]
      · simp [h₁]

theorem borelQSeriesHom_constHom {s : F} (hs : NumberField.IsTotallyPositive s) (t : F)
    {M M' : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hMs : ∀ ν ∈ (M : FractionalIdeal (𝓞 F)⁰ F), s * ν ∈ (M' : FractionalIdeal (𝓞 F)⁰ F)) (c : ℂ) :
    borelQSeriesHom hs t hMs (FormalQSeries.constHom c) = FormalQSeries.constHom c := by
  ext ν'
  have hs0 : s ≠ 0 := ne_zero_of_isTotallyPositive hs
  change (if h : s⁻¹ * ν'.1 ∈ _ then _ else 0) = if ν' = PosSupport.zero M' then c else 0
  by_cases h0 : ν' = PosSupport.zero M'
  · subst h0
    have hm : s⁻¹ * (PosSupport.zero M').1 ∈ (M : FractionalIdeal (𝓞 F)⁰ F) := by
      change s⁻¹ * 0 ∈ _; rw [mul_zero]; exact (M : FractionalIdeal (𝓞 F)⁰ F).zero_mem
    simp only [hm, ↓reduceDIte, ↓reduceIte]
    have hz : posSupportInv hs (PosSupport.zero M') hm = PosSupport.zero M :=
      Subtype.ext (by change s⁻¹ * 0 = 0; ring)
    rw [hz]; change (if PosSupport.zero M = PosSupport.zero M then c else 0) * _ = c
    simp [PosSupport.zero]
  · simp only [h0, ↓reduceIte]; split_ifs with hm
    · have hne : posSupportInv hs ν' hm ≠ PosSupport.zero M := fun heq ↦
        h0 (Subtype.ext ((mul_eq_zero.mp (congrArg Subtype.val heq)).resolve_left (inv_ne_zero hs0)))
      change (if posSupportInv hs ν' hm = PosSupport.zero M then c else 0) * _ = 0
      simp [hne]
    · rfl

theorem isConvergentQSeries_borelQSeriesHom {s : F} (hs : NumberField.IsTotallyPositive s) (t : F)
    {M M' : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hMs : ∀ ν ∈ (M : FractionalIdeal (𝓞 F)⁰ F), s * ν ∈ (M' : FractionalIdeal (𝓞 F)⁰ F))
    {f : FormalQSeries F M ℂ} {Ffn : HilbertHalfSpace F → ℂ} (hf : IsConvergentQSeries f Ffn) :
    IsConvergentQSeries (borelQSeriesHom hs t hMs f)
      (fun τ ↦ Ffn (borelMat s t (ne_zero_of_isTotallyPositive hs) • τ)) := by
  intro τ
  have hs0 : s ≠ 0 := ne_zero_of_isTotallyPositive hs
  let emb := posSupportMul hs hMs
  have hemb_inj : Function.Injective emb := fun a b h ↦
    Subtype.ext (mul_left_cancel₀ hs0 (congrArg Subtype.val h))
  let τ' := borelMat s t hs0 • τ
  have hterm_emb (ν : PosSupport M) :
      (borelQSeriesHom hs t hMs f).coeff (emb ν) * eF (emb ν).1 τ = f.coeff ν * eF ν.1 τ' := by
    have hm : s⁻¹ * (emb ν).1 ∈ (M : FractionalIdeal (𝓞 F)⁰ F) := by
      change s⁻¹ * (s * ν.1) ∈ _; rw [inv_mul_cancel_left₀ hs0]; exact ν.2.1
    change (if h : s⁻¹ * (emb ν).1 ∈ _ then _ else 0) * eF (s * ν.1) τ = _
    simp only [hm, ↓reduceDIte]
    have hν : posSupportInv hs (emb ν) hm = ν :=
      Subtype.ext (by change s⁻¹ * (s * ν.1) = ν.1; exact inv_mul_cancel_left₀ hs0 _)
    rw [hν, mul_assoc, show s⁻¹ * (emb ν).1 = ν.1 from inv_mul_cancel_left₀ hs0 _, ← eF_borelMat hs t ν.1 τ]
  have hterm_off (ν' : PosSupport M') (hnot : ν' ∉ Set.range emb) :
      (borelQSeriesHom hs t hMs f).coeff ν' * eF ν'.1 τ = 0 := by
    have hm : s⁻¹ * ν'.1 ∉ (M : FractionalIdeal (𝓞 F)⁰ F) := fun hm ↦ hnot <|
      ⟨posSupportInv hs ν' hm, Subtype.ext (mul_inv_cancel_left₀ hs0 ν'.1)⟩
    change (if h : s⁻¹ * ν'.1 ∈ _ then _ else 0) * _ = 0
    simp [hm]
  refine ⟨?_, ?_⟩
  · have h1 : Summable (fun ν : PosSupport M ↦ ‖(borelQSeriesHom hs t hMs f).coeff (emb ν) * eF (emb ν).1 τ‖) :=
      (hf τ').1.congr fun ν ↦ by rw [hterm_emb ν]
    exact (Function.Injective.summable_iff hemb_inj fun ν' hnot ↦ by rw [hterm_off ν' hnot, norm_zero]).mp h1
  · have h1 : HasSum (fun ν : PosSupport M ↦ (borelQSeriesHom hs t hMs f).coeff (emb ν) * eF (emb ν).1 τ) (Ffn τ') :=
      (hf τ').2.congr_fun fun ν ↦ hterm_emb ν
    exact (Function.Injective.hasSum_iff hemb_inj fun ν' hnot ↦ hterm_off ν' hnot).mp h1

theorem mapFormalQSeries_borelQSeriesHom {σ_ℂ : ℂ ≃+* ℂ} {D c_σ : ℕ} (hD : 0 < D)
    (hζσ : σ_ℂ (Complex.exp (2 * Real.pi * Complex.I / (D : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I / (D : ℂ)) ^ c_σ)
    {s : F} (hs : NumberField.IsTotallyPositive s) (t : F)
    {M M' : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hMs : ∀ ν ∈ (M : FractionalIdeal (𝓞 F)⁰ F), s * ν ∈ (M' : FractionalIdeal (𝓞 F)⁰ F))
    (hDt : ∀ ν ∈ (M : FractionalIdeal (𝓞 F)⁰ F),
      (D : F) * (ν * t) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (f : FormalQSeries F M ℂ) :
    TateCuspData.mapFormalQSeries σ_ℂ (borelQSeriesHom hs t hMs f) =
      borelQSeriesHom hs ((c_σ : F) * t) hMs (TateCuspData.mapFormalQSeries σ_ℂ f) := by
  ext ν'
  change σ_ℂ (if h : s⁻¹ * ν'.1 ∈ _ then _ else 0) = if h : s⁻¹ * ν'.1 ∈ _ then _ else 0
  split_ifs with h
  · rw [map_mul, exp_two_pi_I_sigma hD hζσ (hDt _ h)]
    congr 2; congr 1
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [map_mul, map_natCast, Complex.ofReal_mul, Complex.ofReal_natCast]; ring
  · exact map_zero σ_ℂ

end BorelQSeries

section GalShiftedMat

variable {F : Type} [Field F]

/-- Shifted Galois-Bruhat matrix `γ̃` with `det γ̃ = det γ` and
`γ̃ • τ = E21 (d_σ * c / α) • (borelMat (α²/Δ) (c_σ * αβ/Δ) • τ)`. -/
def galShiftedMat (γ : GL (Fin 2) F) (hα : (γ : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0)
    (D c_σ d_σ q₀ : ℕ) (hcd : c_σ * d_σ = 1 + q₀ * D) : GL (Fin 2) F :=
  let α := (γ : Matrix (Fin 2) (Fin 2) F) 0 0
  let β := (γ : Matrix (Fin 2) (Fin 2) F) 0 1
  let c := (γ : Matrix (Fin 2) (Fin 2) F) 1 0
  let δ := (γ : Matrix (Fin 2) (Fin 2) F) 1 1
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    !![α, (c_σ : F) * β; (d_σ : F) * c, δ + (q₀ : F) * (D : F) * (β * c / α)] <| by
    have hdetγ : α * δ - β * c = (γ.det : F) := by
      rw [← Matrix.det_fin_two]; exact (Matrix.GeneralLinearGroup.val_det_apply γ).symm
    have hcdF : (c_σ : F) * (d_σ : F) = 1 + (q₀ : F) * (D : F) := by
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using congrArg (Nat.cast (R := F)) hcd
    have hmul : α * ((q₀ : F) * (D : F) * (β * c / α)) = (q₀ : F) * (D : F) * (β * c) := by
      rw [show α * ((q₀ : F) * (D : F) * (β * c / α)) = (q₀ : F) * (D : F) * (β * c) * (α / α) by ring,
        div_self hα, mul_one]
    rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show α * (δ + (q₀ : F) * (D : F) * (β * c / α)) - (c_σ : F) * β * ((d_σ : F) * c) = (γ.det : F) by
      rw [← hdetγ, mul_add, hmul]; linear_combination -(β * c) * hcdF]
    exact γ.det.ne_zero

lemma galShiftedMat_coe (γ : GL (Fin 2) F) (hα : (γ : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0)
    (D c_σ d_σ q₀ : ℕ) (hcd : c_σ * d_σ = 1 + q₀ * D) :
    (galShiftedMat γ hα D c_σ d_σ q₀ hcd : Matrix (Fin 2) (Fin 2) F) =
      !![(γ : Matrix (Fin 2) (Fin 2) F) 0 0, (c_σ : F) * (γ : Matrix (Fin 2) (Fin 2) F) 0 1;
        (d_σ : F) * (γ : Matrix (Fin 2) (Fin 2) F) 1 0,
        (γ : Matrix (Fin 2) (Fin 2) F) 1 1 +
          (q₀ : F) * (D : F) * ((γ : Matrix (Fin 2) (Fin 2) F) 0 1 *
            (γ : Matrix (Fin 2) (Fin 2) F) 1 0 / (γ : Matrix (Fin 2) (Fin 2) F) 0 0)] := rfl

lemma galShiftedMat_det (γ : GL (Fin 2) F) (hα : (γ : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0)
    (D c_σ d_σ q₀ : ℕ) (hcd : c_σ * d_σ = 1 + q₀ * D) :
    (galShiftedMat γ hα D c_σ d_σ q₀ hcd).det = γ.det := by
  apply Units.ext
  have hdetγ : (γ : Matrix (Fin 2) (Fin 2) F) 0 0 * (γ : Matrix (Fin 2) (Fin 2) F) 1 1 -
      (γ : Matrix (Fin 2) (Fin 2) F) 0 1 * (γ : Matrix (Fin 2) (Fin 2) F) 1 0 = (γ.det : F) := by
    rw [← Matrix.det_fin_two]; exact (Matrix.GeneralLinearGroup.val_det_apply γ).symm
  have hcdF : (c_σ : F) * (d_σ : F) = 1 + (q₀ : F) * (D : F) := by
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using congrArg (Nat.cast (R := F)) hcd
  have hmul : (γ : Matrix (Fin 2) (Fin 2) F) 0 0 *
      ((q₀ : F) * (D : F) * ((γ : Matrix (Fin 2) (Fin 2) F) 0 1 *
        (γ : Matrix (Fin 2) (Fin 2) F) 1 0 / (γ : Matrix (Fin 2) (Fin 2) F) 0 0)) =
      (q₀ : F) * (D : F) * ((γ : Matrix (Fin 2) (Fin 2) F) 0 1 * (γ : Matrix (Fin 2) (Fin 2) F) 1 0) := by
    rw [mul_comm ((γ : Matrix (Fin 2) (Fin 2) F) 0 0), mul_assoc, div_mul_cancel₀ _ hα]
  change (galShiftedMat γ hα D c_σ d_σ q₀ hcd : Matrix (Fin 2) (Fin 2) F).det = (γ.det : F)
  rw [galShiftedMat_coe, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← hdetγ, mul_add, hmul]
  linear_combination -((γ : Matrix (Fin 2) (Fin 2) F) 0 1 * (γ : Matrix (Fin 2) (Fin 2) F) 1 0) * hcdF

lemma galShiftedMat_00_ne_zero {γ : GL (Fin 2) F} (hα : (γ : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0)
    (D c_σ d_σ q₀ : ℕ) (hcd : c_σ * d_σ = 1 + q₀ * D) :
    (galShiftedMat γ hα D c_σ d_σ q₀ hcd : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0 := hα

/-- Explicit entries of `δ_gal := galShiftedMat γ * γ⁻¹` (determinant `1`, zero `c_σ⁻¹`!). -/
theorem deltaGal_entries (γ : GL (Fin 2) F) (hα : (γ : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0)
    (D c_σ d_σ q₀ : ℕ) (hcd : c_σ * d_σ = 1 + q₀ * D) :
    let α := (γ : Matrix (Fin 2) (Fin 2) F) 0 0
    let β := (γ : Matrix (Fin 2) (Fin 2) F) 0 1
    let c := (γ : Matrix (Fin 2) (Fin 2) F) 1 0
    let δ := (γ : Matrix (Fin 2) (Fin 2) F) 1 1
    let Δ : F := (γ.det : F)
    let δg : GL (Fin 2) F := galShiftedMat γ hα D c_σ d_σ q₀ hcd * γ⁻¹
    δg.det = 1 ∧
    (δg : Matrix (Fin 2) (Fin 2) F) 0 0 - 1 = -((c_σ : F) - 1) * (β * c / Δ) ∧
    (δg : Matrix (Fin 2) (Fin 2) F) 0 1 = ((c_σ : F) - 1) * (α * β / Δ) ∧
    (δg : Matrix (Fin 2) (Fin 2) F) 1 0 =
      ((d_σ : F) - 1) * (c * δ / Δ) - (q₀ : F) * (D : F) * (β * c ^ 2 / (α * Δ)) ∧
    (δg : Matrix (Fin 2) (Fin 2) F) 1 1 - 1 =
      (1 - (d_σ : F) + (q₀ : F) * (D : F)) * (β * c / Δ) := by
  intro α β c δ Δ δg
  have hΔ : Δ ≠ 0 := γ.det.ne_zero
  have hdetγ : α * δ - β * c = Δ := by
    rw [← Matrix.det_fin_two]; exact (Matrix.GeneralLinearGroup.val_det_apply γ).symm
  have hγinv : ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      !![δ / Δ, -β / Δ; -c / Δ, α / Δ] := by
    have hmul : (γ : Matrix (Fin 2) (Fin 2) F) * !![δ / Δ, -β / Δ; -c / Δ, α / Δ] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · change α * (δ / Δ) + β * (-c / Δ) = 1; field_simp [hΔ]; linear_combination hdetγ
      · change α * (-β / Δ) + β * (α / Δ) = 0; ring
      · change c * (δ / Δ) + δ * (-c / Δ) = 0; ring
      · change c * (-β / Δ) + δ * (α / Δ) = 1; field_simp [hΔ]; linear_combination hdetγ
    have h1 : (γ : Matrix (Fin 2) (Fin 2) F) * ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have h2 := congrArg (((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * ·) (hmul.trans h1.symm)
    simpa [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul] using h2.symm
  refine ⟨by simp [δg, galShiftedMat_det], ?_, ?_, ?_, ?_⟩
  · change ((galShiftedMat γ hα D c_σ d_σ q₀ hcd : Matrix (Fin 2) (Fin 2) F) *
      ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) 0 0 - 1 = _
    rw [galShiftedMat_coe, hγinv, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    dsimp only [α, β, c, δ] at hdetγ ⊢; field_simp [hΔ]; linear_combination hdetγ
  · change ((galShiftedMat γ hα D c_σ d_σ q₀ hcd : Matrix (Fin 2) (Fin 2) F) *
      ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) 0 1 = _
    rw [galShiftedMat_coe, hγinv, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    dsimp only [α, β, c, δ]; field_simp [hΔ]; ring
  · change ((galShiftedMat γ hα D c_σ d_σ q₀ hcd : Matrix (Fin 2) (Fin 2) F) *
      ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) 1 0 = _
    rw [galShiftedMat_coe, hγinv, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    dsimp only [α, β, c, δ]; field_simp [hα, hΔ]; ring
  · change ((galShiftedMat γ hα D c_σ d_σ q₀ hcd : Matrix (Fin 2) (Fin 2) F) *
      ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) 1 1 - 1 = _
    rw [galShiftedMat_coe, hγinv, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    dsimp only [α, β, c, δ] at hdetγ ⊢; field_simp [hα, hΔ]; linear_combination hdetγ

end GalShiftedMat

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
