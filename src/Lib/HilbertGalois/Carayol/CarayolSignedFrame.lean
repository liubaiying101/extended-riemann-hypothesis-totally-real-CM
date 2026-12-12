module

public import Lib.HilbertGalois.Carayol.CarayolRealSplitting
public import Lib.HilbertGalois.Carayol.CarayolSelfDualBase
public import Lib.HilbertGalois.Carayol.CarayolSimilGroup
import Lib.Adelic.Adeles.StrongApproximation
import Lib.HilbertGalois.Carayol.CarayolSelfDualLocalDuality
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.Tactic.Lemma
import TauCeti.Analysis.SpecialFunctions.Complex.Circle.Basic

/-!
# Signed Carayol frames `(β, x)`, uniform polarization integrality, and fixed dual torsion

Defines `carayolBetaForm α β`, `IsCarayolFrameFor β x`, `IsCarayolPosBeta e₀ β`, and the
concretely inhabited `CarayolSignedFrame` (inhabited by `(1, 1)` and closed under right `G'(𝔸_f)`
multiplication). Proves uniform `N₀`-integrality and canonical `AddEquiv` to `carayolBaseDualQuot`.
-/

@[expose] public section
noncomputable section

open NumberField Complex Matrix
open scoped Quaternion Matrix NumberField ComplexOrder

namespace Lib.HilbertGalois.Carayol
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- Twisted rational alternating form `ψ_β(x, y) = Tr_{E_d/ℚ}(trd_B(x · √(-d) · β · y* · α))`. -/
def carayolBetaForm {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (α : (carayolAlg D (cmCompositum F d))ˣ) (β x y : carayolAlg D (cmCompositum F d)) : ℚ :=
  Algebra.trace ℚ (cmCompositum F d) (quatTrd (x * carayolSkewElem F D d * β * carayolStar y * α.val))

/-- `x ∈ B(𝔸_f)ˣ` is an adelic frame for `β ∈ Bˣ`: `β* = β` and `β_f = ε · (x · x*)`, `ε ∈ Ô ℚˣ`. -/
def IsCarayolFrameFor {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (β : (carayolAlg D (cmCompositum F d))ˣ) (x : carayolAdelicUnits D (cmCompositum F d)) : Prop :=
  carayolStar β.val = β.val ∧ ∃ ε : (New.Ô ℚ)ˣ,
    carayolDiagEmbE D (cmCompositum F d) β.val =
      carayolCMInclAdelic D (cmCompositum F d)
        (New.finAdeleIncl ℚ (cmCompositum F d) (ε.val : New.𝔸f ℚ)) * (x.val * carayolStarAdelic x.val)

/-- Signature `(1, 1)` at `τ₀` and `(0, 2)` at `τ ≠ τ₀` for Hermitian `β ∈ Bˣ`. -/
def IsCarayolPosBeta {D : QuatAlg F} {τ₀ : InfinitePlace F} {d : ℕ} [Fact (d % 4 = 3)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (β : (carayolAlg D (cmCompositum F d))ˣ) : Prop :=
  (∃ g₀ : GL (Fin 2) ℂ, splitQuatToMat F d e₀ β.val = g₀.val * ((-sympJ0C) * g₀.valᴴ * sympJ0C)) ∧
  ∀ τ : InfinitePlace F, τ ≠ τ₀ → (ramQuatToMat F d τ β.val).PosDef

/-- Concretely inhabited signed Carayol frame `(β, x)`. -/
structure CarayolSignedFrame {D : QuatAlg F} {τ₀ : InfinitePlace F} (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) where
  β : (carayolAlg D (cmCompositum F d))ˣ
  x : carayolAdelicUnits D (cmCompositum F d)
  isFrame : IsCarayolFrameFor β x
  isPos : IsCarayolPosBeta e₀ β

theorem carayolSignedFrameOne_props {D : QuatAlg F} {τ₀ : InfinitePlace F} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] (hindef : D.IsIndefiniteCurveQuat τ₀)
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) :
    IsCarayolFrameFor (D := D) (d := d) 1 1 ∧ IsCarayolPosBeta (D := D) (d := d) e₀ 1 := by
  have _ := hindef
  have hstarA1 : carayolStarAdelic (1 : carayolAdelicAlg D (cmCompositum F d)) = 1 := by ext <;> simp [carayolStarAdelic]
  have hsymp : (-sympJ0C) * sympJ0C = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [sympJ0C]
  refine ⟨⟨by ext <;> simp [carayolStar], 1, by simp [hstarA1, carayolCMInclAdelic]⟩,
    ⟨1, by simpa [hsymp] using (splitQuatToMat_hom_and_trace d e₀).1⟩, fun τ _ ↦ ?_⟩
  have hram1 : ramQuatToMat F (D := D) d τ 1 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [ramQuatToMat]
  simpa [hram1] using Matrix.PosDef.one

/-- Concrete inhabitant `(β = 1, x = 1)` of `CarayolSignedFrame`. -/
def carayolSignedFrameOne {D : QuatAlg F} {τ₀ : InfinitePlace F} (hindef : D.IsIndefiniteCurveQuat τ₀)
    (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) : CarayolSignedFrame d e₀ :=
  ⟨1, 1, (carayolSignedFrameOne_props hindef e₀).1, (carayolSignedFrameOne_props hindef e₀).2⟩

theorem carayolScaleUnit_mul_inv {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    {c : ℚ} (hc : 0 < c) (β : (carayolAlg D (cmCompositum F d))ˣ) :
    ((c : cmCompositum F d) • β.val) * ((c⁻¹ : cmCompositum F d) • (β⁻¹ : _).val) = 1 ∧
    ((c⁻¹ : cmCompositum F d) • (β⁻¹ : _).val) * ((c : cmCompositum F d) • β.val) = 1 := by
  let _ := ‹NumberField.IsTotallyReal F›
  have hc0 : (c : cmCompositum F d) ≠ 0 := Rat.cast_ne_zero.mpr hc.ne'
  refine ⟨?_, ?_⟩ <;> rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  · rw [mul_inv_cancel₀ hc0, one_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  · rw [inv_mul_cancel₀ hc0, one_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one]

/-- Positive rational scaling of a unit `β ∈ Bˣ` by `c > 0`. -/
def carayolScaleUnit {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    (c : ℚ) (hc : 0 < c) (β : (carayolAlg D (cmCompositum F d))ˣ) :
    (carayolAlg D (cmCompositum F d))ˣ :=
  ⟨(c : cmCompositum F d) • β.val, (c⁻¹ : cmCompositum F d) • (β⁻¹ : _).val,
    (carayolScaleUnit_mul_inv hc β).1, (carayolScaleUnit_mul_inv hc β).2⟩

omit [NumberField F] [IsTotallyReal F] [Algebra F New.Ω] in
private lemma carayolStar_smul_real {D : QuatAlg F} {E : Type} [Field E] [StarRing E]
    [Algebra F E] {r : E} (hr : star r = r) (x : carayolAlg D E) :
    carayolStar (r • x) = r • carayolStar x := by
  rcases x with ⟨_, _, _, _⟩; ext <;> simp [carayolStar, smul_eq_mul, hr]

omit [NumberField F] [IsTotallyReal F] [Algebra F New.Ω] in
private lemma carayolCMInclAdelic_comm {D : QuatAlg F} {E : Type} [Field E] [NumberField E]
    [Algebra F E] (e : New.𝔸f E) (z : carayolAdelicAlg D E) :
    z * carayolCMInclAdelic D E e = carayolCMInclAdelic D E e * z := by
  rcases z with ⟨_, _, _, _⟩; ext <;> simp [carayolCMInclAdelic] <;> ring

theorem carayolSignedFrameMulSimil_props {D : QuatAlg F} {τ₀ : InfinitePlace F} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ}
    (f : CarayolSignedFrame d e₀) (g : carayolSimilAdelic D d) :
    let β' := carayolScaleUnit (carayolSimilScaleVal g) (carayolSimilScaleVal_pos g) f.β
    IsCarayolFrameFor β' (f.x * g.val) ∧ IsCarayolPosBeta e₀ β' := by
  let c := carayolSimilScaleVal g; have hc : 0 < c := carayolSimilScaleVal_pos g
  let ε₂ : (New.Ô ℚ)ˣ := g.property.choose_spec.choose
  have hg := g.property.choose_spec.choose_spec.2; obtain ⟨hf_herm, ε₁, hf_eq⟩ := f.isFrame
  refine ⟨⟨?_, ε₁ * ε₂⁻¹, ?_⟩, ?_, fun τ hτ ↦ ?_⟩
  · change carayolStar ((c : cmCompositum F d) • f.β.val) = (c : cmCompositum F d) • f.β.val
    rw [carayolStar_smul_real (by simp), hf_herm]
  · change carayolDiagEmbE D (cmCompositum F d) ((c : cmCompositum F d) • f.β.val) =
      carayolCMInclAdelic D (cmCompositum F d) (New.finAdeleIncl ℚ (cmCompositum F d)
        ((ε₁ * ε₂⁻¹).val : New.𝔸f ℚ)) * ((f.x.val * g.val.val) * carayolStarAdelic (f.x.val * g.val.val))
    have hsmul : carayolDiagEmbE D (cmCompositum F d) ((c : cmCompositum F d) • f.β.val) =
        carayolCMInclAdelic D (cmCompositum F d) (New.finAdeleIncl ℚ (cmCompositum F d) (c : New.𝔸f ℚ)) *
          carayolDiagEmbE D (cmCompositum F d) f.β.val := by
      rw [show ((c : cmCompositum F d) • f.β.val : carayolAlg D (cmCompositum F d)) =
        ⟨(c : cmCompositum F d), 0, 0, 0⟩ * f.β.val from by rcases f.β.val with ⟨_, _, _, _⟩; ext <;> simp [smul_eq_mul], map_mul]
      congr 1; ext <;> simp [carayolDiagEmbE, quatMap, carayolCMInclAdelic, New.adeleMap_algebraMap]
    rw [hsmul, hf_eq, Units.val_mul, carayolStarAdelic_mul (cmCompositum_star_algebraMap F d),
      mul_assoc f.x.val g.val.val, ← mul_assoc g.val.val, hg,
      ← mul_assoc f.x.val (carayolCMInclAdelic D (cmCompositum F d) _), carayolCMInclAdelic_comm _ f.x.val,
      mul_assoc _ f.x.val, ← mul_assoc (carayolCMInclAdelic D (cmCompositum F d) _),
      ← mul_assoc (carayolCMInclAdelic D (cmCompositum F d) _)]
    congr 1; rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]; congr 2
    have hε : ((ε₁ * ε₂⁻¹ : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ) * (ε₂.val : New.𝔸f ℚ) = (ε₁.val : New.𝔸f ℚ) := by
      exact_mod_cast (show ((ε₁ * ε₂⁻¹) * ε₂ : (New.Ô ℚ)ˣ).val.val = ε₁.val.val by simp)
    rw [← hε]; dsimp only [c, carayolSimilScaleVal, ε₂]; push_cast; ring
  · obtain ⟨g₀, hg₀⟩ := f.isPos.1; let s : ℝ := Real.sqrt c
    have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hc)).ne'
    let g₁ : GL (Fin 2) ℂ := ⟨(s : ℂ) • g₀.val, (s : ℂ)⁻¹ • (g₀⁻¹ : _).val,
      by rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hsC, one_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one],
      by rw [smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ hsC, one_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one]⟩
    have hsp : splitQuatToMat F d e₀ ((c : cmCompositum F d) • f.β.val) = (c : ℂ) • splitQuatToMat F d e₀ f.β.val := by
      rcases f.β.val with ⟨_, _, _, _⟩; simp [splitQuatToMat, smul_eq_mul, smul_add, smul_smul]
    have hs2 : (s : ℂ) * (s : ℂ) = (c : ℂ) := by exact_mod_cast Real.mul_self_sqrt (by exact_mod_cast hc.le)
    have hg1H : g₁.valᴴ = (s : ℂ) • g₀.valᴴ := by
      change ((s : ℂ) • g₀.val)ᴴ = _; rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
    refine ⟨g₁, ?_⟩; change splitQuatToMat F d e₀ ((c : cmCompositum F d) • f.β.val) = ((s : ℂ) • g₀.val) * (-sympJ0C * g₁.valᴴ * sympJ0C)
    rw [hsp, hg₀, hg1H, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, hs2]
  · have hram : ramQuatToMat F d τ ((c : cmCompositum F d) • f.β.val) = (c : ℂ) • ramQuatToMat F d τ f.β.val := by
      rcases f.β.val with ⟨_, _, _, _⟩; ext i j; fin_cases i <;> fin_cases j <;> simp [ramQuatToMat, smul_eq_mul] <;> ring
    change (ramQuatToMat F d τ ((c : cmCompositum F d) • f.β.val)).PosDef
    rw [hram]; exact (f.isPos.2 τ hτ).smul (Complex.zero_lt_real.mpr (by exact_mod_cast hc))

/-- Right action of `G'(𝔸_f)` on `CarayolSignedFrame`: `(β, x) · g = (scale(g) · β, x · g)`. -/
def carayolSignedFrameMulSimil {D : QuatAlg F} {τ₀ : InfinitePlace F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ}
    (f : CarayolSignedFrame d e₀) (g : carayolSimilAdelic D d) : CarayolSignedFrame d e₀ :=
  ⟨carayolScaleUnit (carayolSimilScaleVal g) (carayolSimilScaleVal_pos g) f.β, f.x * g.val,
    (carayolSignedFrameMulSimil_props f g).1, (carayolSignedFrameMulSimil_props f g).2⟩

def carayolFrameDualSet {D : QuatAlg F} {τ₀ : InfinitePlace F} (𝒪 : D.QuatOrder) (d : ℕ)
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ}
    (α : (carayolAlg D (cmCompositum F d))ˣ) (Q : Finset ℕ) (b : ℕ → ℤ) (N₀ : ℕ)
    (f : CarayolSignedFrame d e₀) : Set (carayolAlg D (cmCompositum F d)) :=
  {y | ∀ a ∈ carayolSelfDualFrameLat 𝒪 d α Q b f.x, ∃ m : ℤ, (N₀ : ℚ) * carayolBetaForm α f.β.val a y = m}

theorem carayolFrameDualSet_props {D : QuatAlg F} {τ₀ : InfinitePlace F} (𝒪 : D.QuatOrder)
    (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ}
    (α : (carayolAlg D (cmCompositum F d))ˣ) (Q : Finset ℕ) (b : ℕ → ℤ) (N₀ : ℕ)
    (f : CarayolSignedFrame d e₀) :
    (0 : carayolAlg D (cmCompositum F d)) ∈ carayolFrameDualSet 𝒪 d α Q b N₀ f ∧
    (∀ {y₁ y₂}, y₁ ∈ carayolFrameDualSet 𝒪 d α Q b N₀ f → y₂ ∈ carayolFrameDualSet 𝒪 d α Q b N₀ f →
      y₁ + y₂ ∈ carayolFrameDualSet 𝒪 d α Q b N₀ f) ∧
    (∀ (n : ℤ) {y}, y ∈ carayolFrameDualSet 𝒪 d α Q b N₀ f →
      n • y ∈ carayolFrameDualSet 𝒪 d α Q b N₀ f) := by
  have hs0 : carayolStar (0 : carayolAlg D (cmCompositum F d)) = 0 := by ext <;> simp [carayolStar]
  have hsa (x y : carayolAlg D (cmCompositum F d)) : carayolStar (x + y) = carayolStar x + carayolStar y := by
    rcases x with ⟨_, _, _, _⟩; rcases y with ⟨_, _, _, _⟩; ext <;> simp [carayolStar, add_comm]
  refine ⟨fun a _ ↦ ⟨0, by simp [carayolBetaForm, hs0]⟩, fun {y₁ y₂} hy₁ hy₂ a ha ↦ ?_, fun n {y} hy a ha ↦ ?_⟩
  · obtain ⟨m₁, hm₁⟩ := hy₁ a ha; obtain ⟨m₂, hm₂⟩ := hy₂ a ha
    have hadd : carayolBetaForm α f.β.val a (y₁ + y₂) = carayolBetaForm α f.β.val a y₁ + carayolBetaForm α f.β.val a y₂ := by
      simp only [carayolBetaForm, hsa, mul_add, add_mul, map_add]
    exact ⟨m₁ + m₂, by rw [hadd, mul_add, hm₁, hm₂]; push_cast; ring⟩
  · obtain ⟨m, hm⟩ := hy a ha
    have hsz (z : carayolAlg D (cmCompositum F d)) : carayolStar (n • z) = n • carayolStar z := by
      rcases z with ⟨_, _, _, _⟩; ext <;> simp [carayolStar, zsmul_eq_mul]
    have hsm : carayolBetaForm α f.β.val a (n • y) = (n : ℚ) * carayolBetaForm α f.β.val a y := by
      rw [carayolBetaForm, hsz, mul_smul_comm, smul_mul_assoc, map_zsmul, map_zsmul, zsmul_eq_mul]; rfl
    exact ⟨n * m, by rw [hsm, mul_left_comm, hm]; push_cast; ring⟩

/-- Dual lattice `Λ_x(ℳ)^∨` with respect to `N₀ · carayolBetaForm α f.β`. -/
def carayolFrameDualLat {D : QuatAlg F} {τ₀ : InfinitePlace F} (𝒪 : D.QuatOrder) (d : ℕ)
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ}
    (α : (carayolAlg D (cmCompositum F d))ˣ) (Q : Finset ℕ) (b : ℕ → ℤ) (N₀ : ℕ)
    (f : CarayolSignedFrame d e₀) : Submodule ℤ (carayolAlg D (cmCompositum F d)) :=
  ⟨⟨⟨carayolFrameDualSet 𝒪 d α Q b N₀ f, (carayolFrameDualSet_props 𝒪 d α Q b N₀ f).2.1⟩,
    (carayolFrameDualSet_props 𝒪 d α Q b N₀ f).1⟩,
    fun n _ hy ↦ (carayolFrameDualSet_props 𝒪 d α Q b N₀ f).2.2 n hy⟩

omit [NumberField F] [IsTotallyReal F] [Algebra F New.Ω] in
private lemma psi_finAdeleIncl_mul (E : Type) [Field E] [NumberField E] (u : New.𝔸f ℚ) (z : E) :
    New.ψf E (New.finAdeleIncl ℚ E u * algebraMap E (New.𝔸f E) z) =
      New.ψf ℚ (u * algebraMap ℚ (New.𝔸f ℚ) (Algebra.trace ℚ E z)) := by
  refine New.denseRange_algebraMap_finAdele.eq (fun q : ℚ ↦ ?_)
    (New.continuous_ψf.comp ((New.continuous_adeleMap _).mul continuous_const))
    (New.continuous_ψf.comp (continuous_id.mul continuous_const)) u
  dsimp only [Function.comp_def, Pi.mul_apply, id_eq]
  rw [New.adeleMap_algebraMap, ← map_mul, New.ψf_coe, ← map_mul, New.ψf_coe,
    Algebra.trace_self_apply, ← Algebra.smul_def, map_smul, smul_eq_mul]

omit [NumberField F] [IsTotallyReal F] [Algebra F New.Ω] in
private lemma psi_rat_unit_mul_eq_one_iff (ε : (New.Ô ℚ)ˣ) (r : ℚ) :
    New.ψf ℚ ((ε.val : New.𝔸f ℚ) * algebraMap ℚ (New.𝔸f ℚ) r) = 1 ↔ ∃ m : ℤ, r = m := by
  refine ⟨fun h ↦ ?_, fun ⟨m, hm⟩ ↦ New.ψf_eq_one_of_mem
    (mul_mem ε.val.property (by rw [hm, map_intCast]; exact intCast_mem (New.Ô ℚ) m))⟩
  let x : New.𝔸f ℚ := (ε.val : New.𝔸f ℚ) * algebraMap ℚ (New.𝔸f ℚ) r
  obtain ⟨q, hq⟩ := New.exists_sub_mem_Ô x
  have hfq : Real.fourierChar (q : ℝ) = 1 := by
    rw [← Algebra.trace_self_apply q, ← New.ψf_coe]
    have hsub : New.ψf ℚ (x - algebraMap ℚ (New.𝔸f ℚ) q) = 1 := New.ψf_eq_one_of_mem hq
    rwa [AddChar.map_sub_eq_div, h, one_div, inv_eq_one] at hsub
  obtain ⟨m, hm⟩ := Real.fourierChar_eq_one_iff.mp hfq
  have hx_mem : x ∈ New.Ô ℚ := by
    simpa using add_mem hq (show algebraMap ℚ (New.𝔸f ℚ) q ∈ New.Ô ℚ from by
      rw [show q = (m : ℚ) from by exact_mod_cast hm, map_intCast]; exact intCast_mem (New.Ô ℚ) m)
  have heq : ((ε⁻¹ : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ) * x = algebraMap ℚ (New.𝔸f ℚ) r := by
    simp only [x, ← mul_assoc]
    rw [show ((ε⁻¹ : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ) * (ε.val : New.𝔸f ℚ) = 1 by
      exact_mod_cast (show (ε⁻¹ * ε : (New.Ô ℚ)ˣ).val.val = 1 by simp), one_mul]
  obtain ⟨m', hm'⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (New.algebraMap_mem_Ô.mp (heq ▸ mul_mem (ε⁻¹ : (New.Ô ℚ)ˣ).val.property hx_mem))
  exact ⟨m', hm'.symm⟩

private lemma carayolAdelicPairing_frame_iff {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (α : (carayolAlg D (cmCompositum F d))ˣ)
    {β : (carayolAlg D (cmCompositum F d))ˣ} {x : carayolAdelicUnits D (cmCompositum F d)}
    (hframe : IsCarayolFrameFor β x) (N₀ : ℕ) (a y : carayolAlg D (cmCompositum F d)) :
    carayolAdelicPairing α (carayolDiagEmbE D (cmCompositum F d) a * x.val)
      (N₀ • (carayolDiagEmbE D (cmCompositum F d) y * x.val)) = 1 ↔
      ∃ m : ℤ, (N₀ : ℚ) * carayolBetaForm α β.val a y = m := by
  obtain ⟨_, ε, hframe_eq⟩ := hframe
  let e_inv : New.𝔸f ℚ := ((ε⁻¹ : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ)
  have hxx : x.val * carayolStarAdelic x.val =
      carayolCMInclAdelic D (cmCompositum F d) (New.finAdeleIncl ℚ (cmCompositum F d) e_inv) *
        carayolDiagEmbE D (cmCompositum F d) β.val := by
    have hmul := congrArg (carayolCMInclAdelic D (cmCompositum F d) (New.finAdeleIncl ℚ (cmCompositum F d) e_inv) * ·) hframe_eq
    rw [← mul_assoc, ← map_mul, ← map_mul, show e_inv * (ε.val : New.𝔸f ℚ) = 1 by
      dsimp [e_inv]; exact_mod_cast (show (ε⁻¹ * ε : (New.Ô ℚ)ˣ).val.val = 1 by simp), map_one, map_one, one_mul] at hmul
    exact hmul.symm
  have hskew (z : carayolAdelicAlg D (cmCompositum F d)) :
      z * carayolDiagEmbE D (cmCompositum F d) (carayolSkewElem F D d) = carayolDiagEmbE D (cmCompositum F d) (carayolSkewElem F D d) * z := by
    rcases z with ⟨_, _, _, _⟩; ext <;> simp [carayolDiagEmbE, quatMap, carayolSkewElem] <;> ring
  have hstar_nsmul (z : carayolAdelicAlg D (cmCompositum F d)) : carayolStarAdelic (N₀ • z) = N₀ • carayolStarAdelic z := by
    rcases z with ⟨_, _, _, _⟩; ext <;> simp [carayolStarAdelic, nsmul_eq_mul]
  have h_inner : (carayolDiagEmbE D (cmCompositum F d) a * x.val) * carayolDiagEmbE D (cmCompositum F d) (carayolSkewElem F D d) *
      carayolStarAdelic (N₀ • (carayolDiagEmbE D (cmCompositum F d) y * x.val)) * carayolDiagEmbE D (cmCompositum F d) α.val =
      N₀ • (carayolCMInclAdelic D (cmCompositum F d) (New.finAdeleIncl ℚ (cmCompositum F d) e_inv) *
        carayolDiagEmbE D (cmCompositum F d) (a * carayolSkewElem F D d * β.val * carayolStar y * α.val)) := by
    rw [hstar_nsmul, carayolStarAdelic_mul (cmCompositum_star_algebraMap F d), carayolStarAdelic_diagEmbE, mul_smul_comm, smul_mul_assoc]; congr 1
    rw [mul_assoc (carayolDiagEmbE D _ a) x.val, hskew x.val]; simp only [mul_assoc]
    rw [← mul_assoc x.val (carayolStarAdelic x.val), hxx]; simp only [← mul_assoc]
    rw [carayolCMInclAdelic_comm _ (carayolDiagEmbE D _ a * carayolDiagEmbE D _ (carayolSkewElem F D d))]
    simp only [map_mul, mul_assoc]
  have hcm (e : New.𝔸f (cmCompositum F d)) (z : carayolAdelicAlg D (cmCompositum F d)) :
      quatTrd (carayolCMInclAdelic D (cmCompositum F d) e * z) = e * quatTrd z := by
    rcases z with ⟨_, _, _, _⟩; simp [quatTrd, carayolCMInclAdelic]; ring
  have hdiag (w : carayolAlg D (cmCompositum F d)) :
      quatTrd (carayolDiagEmbE D (cmCompositum F d) w) = algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d)) (quatTrd w) := by
    rcases w with ⟨_, _, _, _⟩; simp [quatTrd, carayolDiagEmbE, quatMap, map_ofNat]
  change New.ψf (cmCompositum F d) _ = 1 ↔ _
  rw [h_inner, map_nsmul, hcm, hdiag, nsmul_eq_mul, mul_left_comm,
    ← map_natCast (algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d))), ← map_mul,
    psi_finAdeleIncl_mul, show (N₀ : cmCompositum F d) = (N₀ : ℚ) • (1 : cmCompositum F d) by simp, smul_mul_assoc, one_mul, map_smul, smul_eq_mul]
  exact psi_rat_unit_mul_eq_one_iff ε⁻¹ _

theorem carayolSignedFrame_uniform_integral {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ}
    {α : (carayolAlg D (cmCompositum F d))ˣ} {Q : Finset ℕ} {b : ℕ → ℤ} {N₀ : ℕ}
    (hN₀ : ∀ u ∈ carayolSelfDualAdelicLat 𝒪 d α Q b, ∀ v ∈ carayolSelfDualAdelicLat 𝒪 d α Q b,
      carayolAdelicPairing α u (N₀ • v) = 1) (f : CarayolSignedFrame d e₀) :
    carayolSelfDualFrameLat 𝒪 d α Q b f.x ≤ carayolFrameDualLat 𝒪 d α Q b N₀ f := fun y hy a ha ↦
  (carayolAdelicPairing_frame_iff α f.isFrame N₀ a y).mp (hN₀ _ ha _ hy)

omit [NumberField F] [IsTotallyReal F] [Algebra F New.Ω] in
private lemma continuous_carayolAdelicAlg_mul_right {D : QuatAlg F} {E : Type} [Field E] [NumberField E]
    [Algebra F E] (c : carayolAdelicAlg D E) : Continuous (fun z : carayolAdelicAlg D E ↦ z * c) := by
  have h : Continuous (QuaternionAlgebra.equivTuple (((algebraMap E (New.𝔸f E)).comp (algebraMap F E)) D.a) 0
      (((algebraMap E (New.𝔸f E)).comp (algebraMap F E)) D.b) : carayolAdelicAlg D E → Fin 4 → New.𝔸f E) := continuous_induced_dom
  have h0 : Continuous fun p : carayolAdelicAlg D E ↦ p.re := (continuous_apply 0).comp h; have h1 : Continuous fun p : carayolAdelicAlg D E ↦ p.imI := (continuous_apply 1).comp h
  have h2 : Continuous fun p : carayolAdelicAlg D E ↦ p.imJ := (continuous_apply 2).comp h; have h3 : Continuous fun p : carayolAdelicAlg D E ↦ p.imK := (continuous_apply 3).comp h
  exact continuous_induced_rng.mpr (continuous_pi fun i ↦ by fin_cases i <;> dsimp [Function.comp_def, QuaternionAlgebra.equivTuple] <;> fun_prop)

omit [IsTotallyReal F] [Algebra F New.Ω] in
private lemma denseRange_carayolDiagEmbE_mul {D : QuatAlg F} {E : Type} [Field E] [NumberField E]
    [Algebra F E] (x : carayolAdelicUnits D E) :
    DenseRange (fun y : carayolAlg D E ↦ carayolDiagEmbE D E y * x.val) := by
  let _ := ‹NumberField F›
  let qSymm : (Fin 4 → New.𝔸f E) → carayolAdelicAlg D E := fun v ↦ ⟨v 0, v 1, v 2, v 3⟩
  have hq_cont : Continuous qSymm := continuous_induced_rng.mpr (continuous_pi fun i ↦ by
    fin_cases i <;> [simpa [Function.comp_def, QuaternionAlgebra.equivTuple, qSymm] using continuous_apply (0 : Fin 4);
      simpa [Function.comp_def, QuaternionAlgebra.equivTuple, qSymm] using continuous_apply (1 : Fin 4);
      simpa [Function.comp_def, QuaternionAlgebra.equivTuple, qSymm] using continuous_apply (2 : Fin 4);
      simpa [Function.comp_def, QuaternionAlgebra.equivTuple, qSymm] using continuous_apply (3 : Fin 4)])
  have hq_surj : Function.Surjective qSymm := fun z ↦
    ⟨fun i ↦ match i with | 0 => z.re | 1 => z.imI | 2 => z.imJ | 3 => z.imK, by rcases z with ⟨_, _, _, _⟩; rfl⟩
  have h0 : DenseRange (carayolDiagEmbE D E) := by
    have h_eq : Set.range (carayolDiagEmbE D E) = Set.range (qSymm ∘ Pi.map fun _ : Fin 4 ↦ (algebraMap E (New.𝔸f E) : E → New.𝔸f E)) := by
      ext z; refine ⟨?_, fun ⟨v, hv⟩ ↦ ⟨⟨v 0, v 1, v 2, v 3⟩, hv ▸ by ext <;> rfl⟩⟩
      rintro ⟨y, rfl⟩; exact ⟨fun i ↦ match i with | 0 => y.re | 1 => y.imI | 2 => y.imJ | 3 => y.imK, by ext <;> rfl⟩
    change Dense (Set.range (carayolDiagEmbE D E)); rw [h_eq]
    exact hq_surj.denseRange.comp (DenseRange.piMap fun _ : Fin 4 ↦ New.denseRange_algebraMap_finAdele) hq_cont
  have hR_surj : Function.Surjective (fun z : carayolAdelicAlg D E ↦ z * x.val) := fun z ↦
    ⟨z * (x⁻¹ : _).val, by dsimp; rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]⟩
  exact hR_surj.denseRange.comp h0 (continuous_carayolAdelicAlg_mul_right x.val)

private def carayolAdelicDualLat {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (α : (carayolAlg D (cmCompositum F d))ˣ) (Q : Finset ℕ) (b : ℕ → ℤ) (N₀ : ℕ) :
    AddSubgroup (carayolAdelicAlg D (cmCompositum F d)) where
  carrier := {w | ∀ u ∈ carayolSelfDualAdelicLat 𝒪 d α Q b, carayolAdelicPairing α u (N₀ • w) = 1}
  zero_mem' u _ := by
    have hs0 : carayolStarAdelic (0 : carayolAdelicAlg D (cmCompositum F d)) = 0 := by ext <;> simp [carayolStarAdelic]
    simp [carayolAdelicPairing, hs0]
  add_mem' {w₁ w₂} hw₁ hw₂ u hu := by
    have hsa (x y : carayolAdelicAlg D (cmCompositum F d)) : carayolStarAdelic (x + y) = carayolStarAdelic x + carayolStarAdelic y := by
      rcases x with ⟨_, _, _, _⟩; rcases y with ⟨_, _, _, _⟩; ext <;> simp [carayolStarAdelic, add_comm]
    rw [show carayolAdelicPairing α u (N₀ • (w₁ + w₂)) = carayolAdelicPairing α u (N₀ • w₁) * carayolAdelicPairing α u (N₀ • w₂) from by
      simp only [carayolAdelicPairing, smul_add, hsa, mul_add, add_mul, map_add, AddChar.map_add_eq_mul], hw₁ u hu, hw₂ u hu, mul_one]
  neg_mem' {w} hw u hu := by
    have hsn (x : carayolAdelicAlg D (cmCompositum F d)) : carayolStarAdelic (-x) = -carayolStarAdelic x := by rcases x with ⟨_, _, _, _⟩; ext <;> simp [carayolStarAdelic]
    rw [show carayolAdelicPairing α u (N₀ • (-w)) = (carayolAdelicPairing α u (N₀ • w))⁻¹ from by
      simp only [carayolAdelicPairing, smul_neg, hsn, mul_neg, neg_mul, map_neg, AddChar.map_neg_eq_inv], hw u hu, inv_one]

private lemma frame_dualQuot_equiv_adelic {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {α : (carayolAlg D (cmCompositum F d))ˣ} {Q : Finset ℕ} {b : ℕ → ℤ} {N₀ : ℕ}
    (hN₀ : ∀ u ∈ carayolSelfDualAdelicLat 𝒪 d α Q b, ∀ v ∈ carayolSelfDualAdelicLat 𝒪 d α Q b, carayolAdelicPairing α u (N₀ • v) = 1)
    {β : (carayolAlg D (cmCompositum F d))ˣ} {x : carayolAdelicUnits D (cmCompositum F d)}
    (hframe : IsCarayolFrameFor β x) (L : Submodule ℤ (carayolAlg D (cmCompositum F d)))
    (hL : ∀ y, y ∈ L ↔ ∀ a ∈ carayolSelfDualFrameLat 𝒪 d α Q b x, ∃ m : ℤ, (N₀ : ℚ) * carayolBetaForm α β.val a y = m) :
    Nonempty ((L ⧸ (carayolSelfDualFrameLat 𝒪 d α Q b x).comap L.subtype) ≃+
      (carayolAdelicDualLat 𝒪 d α Q b N₀ ⧸ (carayolSelfDualAdelicLat 𝒪 d α Q b).comap (carayolAdelicDualLat 𝒪 d α Q b N₀).subtype)) := by
  let ℳ := carayolSelfDualAdelicLat 𝒪 d α Q b; let ℳdual := carayolAdelicDualLat 𝒪 d α Q b N₀
  have hℳ_open := (isOpen_and_commensurable_carayolSelfDual 𝒪 d α Q b x).1
  have hℳ_le : ℳ ≤ ℳdual := fun v hv u hu ↦ hN₀ u hu v hv
  have hdom : Continuous (QuaternionAlgebra.equivTuple
      (((algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d))).comp (algebraMap F (cmCompositum F d))) D.a) 0
      (((algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d))).comp (algebraMap F (cmCompositum F d))) D.b) :
      carayolAdelicAlg D (cmCompositum F d) → Fin 4 → New.𝔸f (cmCompositum F d)) := continuous_induced_dom
  have hmem (y : carayolAlg D (cmCompositum F d)) : y ∈ L ↔ carayolDiagEmbE D (cmCompositum F d) y * x.val ∈ ℳdual := by
    rw [hL]; refine ⟨fun hy u hu ↦ ?_, fun hy a ha ↦ (carayolAdelicPairing_frame_iff α hframe N₀ a y).mp (hy _ ha)⟩
    by_contra hne; let v := N₀ • (carayolDiagEmbE D (cmCompositum F d) y * x.val)
    let c := carayolDiagEmbE D (cmCompositum F d) (carayolSkewElem F D d) * carayolStarAdelic v * carayolDiagEmbE D (cmCompositum F d) α.val
    have heq : (fun u' ↦ quatTrd (u' * carayolDiagEmbE D (cmCompositum F d) (carayolSkewElem F D d) * carayolStarAdelic v * carayolDiagEmbE D (cmCompositum F d) α.val)) =
        fun u' ↦ 2 * (u' * c).re := by funext u'; simp [quatTrd, c, mul_assoc]
    have hpair_cont : Continuous (fun u' ↦ carayolAdelicPairing α u' v) := New.continuous_ψf.comp (by
      rw [heq]; exact continuous_const.mul (((continuous_apply 0).comp hdom).comp (continuous_carayolAdelicAlg_mul_right c)))
    obtain ⟨a, haM, hane⟩ := (denseRange_carayolDiagEmbE_mul x).exists_mem_open (hℳ_open.inter (isClosed_singleton.isOpen_compl.preimage hpair_cont)) ⟨u, hu, hne⟩
    exact hane ((carayolAdelicPairing_frame_iff α hframe N₀ a y).mpr (hy a haM))
  let φ : L →+ ℳdual ⧸ ℳ.comap ℳdual.subtype :=
    { toFun y := QuotientAddGroup.mk (⟨carayolDiagEmbE D (cmCompositum F d) y.1 * x.val, (hmem y.1).mp y.2⟩ : ↥ℳdual)
      map_zero' := by
        change (QuotientAddGroup.mk (⟨carayolDiagEmbE D (cmCompositum F d) 0 * x.val, (hmem 0).mp L.zero_mem⟩ : ↥ℳdual) :
          ↥ℳdual ⧸ ℳ.comap ℳdual.subtype) = 0
        rw [QuotientAddGroup.eq_zero_iff]; change carayolDiagEmbE D (cmCompositum F d) 0 * x.val ∈ ℳ; simp [ℳ.zero_mem]
      map_add' y₁ y₂ := QuotientAddGroup.eq.mpr (by
        change -(carayolDiagEmbE D (cmCompositum F d) (y₁.1 + y₂.1) * x.val) + (carayolDiagEmbE D (cmCompositum F d) y₁.1 * x.val + carayolDiagEmbE D (cmCompositum F d) y₂.1 * x.val) ∈ ℳ
        rw [map_add, add_mul, neg_add_cancel]; exact ℳ.zero_mem) }
  have hsurj : Function.Surjective φ := by
    intro q; induction q using QuotientAddGroup.induction_on with | _ w =>
    have hsub_cont : Continuous (fun z : carayolAdelicAlg D (cmCompositum F d) ↦ z - w.1) := by
      refine continuous_induced_rng.mpr (continuous_pi fun i ↦ ?_)
      fin_cases i <;> first | exact ((continuous_apply 0).comp hdom).sub continuous_const | exact ((continuous_apply 1).comp hdom).sub continuous_const | exact ((continuous_apply 2).comp hdom).sub continuous_const | exact ((continuous_apply 3).comp hdom).sub continuous_const
    obtain ⟨y, hyM⟩ := (denseRange_carayolDiagEmbE_mul x).exists_mem_open (hℳ_open.preimage hsub_cont) ⟨w.1, by change w.1 - w.1 ∈ ℳ; rw [sub_self]; exact ℳ.zero_mem⟩
    refine ⟨⟨y, (hmem y).mpr (by simpa using ℳdual.add_mem (hℳ_le hyM) w.2)⟩, QuotientAddGroup.eq.mpr ?_⟩
    change -(carayolDiagEmbE D (cmCompositum F d) y * x.val) + w.1 ∈ ℳ; simpa [neg_add_eq_sub] using ℳ.neg_mem hyM
  have hker : φ.ker = ((carayolSelfDualFrameLat 𝒪 d α Q b x).comap L.subtype).toAddSubgroup := by
    ext ⟨y, hy⟩; change (QuotientAddGroup.mk ⟨carayolDiagEmbE D (cmCompositum F d) y * x.val, _⟩ : ℳdual ⧸ ℳ.comap ℳdual.subtype) = 0 ↔ _; rw [QuotientAddGroup.eq_zero_iff]; rfl
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hker).symm.trans (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)⟩

theorem exists_carayolFrame_dualQuot_equiv {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ}
    {α : (carayolAlg D (cmCompositum F d))ˣ} {Q : Finset ℕ} {b : ℕ → ℤ} {N₀ : ℕ}
    (hN₀ : ∀ u ∈ carayolSelfDualAdelicLat 𝒪 d α Q b, ∀ v ∈ carayolSelfDualAdelicLat 𝒪 d α Q b,
      carayolAdelicPairing α u (N₀ • v) = 1) (f : CarayolSignedFrame d e₀) :
    Nonempty ((carayolFrameDualLat 𝒪 d α Q b N₀ f ⧸
      (carayolSelfDualFrameLat 𝒪 d α Q b f.x).comap (carayolFrameDualLat 𝒪 d α Q b N₀ f).subtype) ≃+
      carayolBaseDualQuot 𝒪 d α Q b N₀) := by
  obtain ⟨e₁⟩ := frame_dualQuot_equiv_adelic 𝒪 d hN₀ f.isFrame (carayolFrameDualLat 𝒪 d α Q b N₀ f) (fun _ ↦ Iff.rfl)
  have hframe1 : IsCarayolFrameFor (D := D) (d := d) 1 1 := ⟨by ext <;> simp [carayolStar], 1, by ext <;> simp [carayolStarAdelic, carayolCMInclAdelic]⟩
  have hL1 (y : carayolAlg D (cmCompositum F d)) : y ∈ carayolBaseDualLat 𝒪 d α Q b N₀ ↔
      ∀ a ∈ carayolSelfDualFrameLat 𝒪 d α Q b 1, ∃ m : ℤ, (N₀ : ℚ) * carayolBetaForm α 1 a y = m := by
    have hform (a : carayolAlg D (cmCompositum F d)) : carayolForm α (carayolTwistSkew F D d α) a y = carayolBetaForm α 1 a y := by
      simp only [carayolForm, carayolTwistSkew, carayolInv, carayolBetaForm]
      have hR : α.val * (α⁻¹ : (carayolAlg D (cmCompositum F d))ˣ).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      congr 2; calc a * (carayolSkewElem F D d * α.val) * ((α⁻¹ : _).val * carayolStar y * α.val)
          = a * carayolSkewElem F D d * (α.val * (α⁻¹ : _).val) * carayolStar y * α.val := by simp only [mul_assoc]
        _ = a * carayolSkewElem F D d * 1 * carayolStar y * α.val := by rw [hR]
    simp_rw [← hform]; rfl
  obtain ⟨e₂⟩ := frame_dualQuot_equiv_adelic 𝒪 d hN₀ hframe1 (carayolBaseDualLat 𝒪 d α Q b N₀) hL1
  exact ⟨e₁.trans e₂.symm⟩
end Lib.HilbertGalois.Carayol
