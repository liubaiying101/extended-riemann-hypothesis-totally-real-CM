module

public import Lib.HilbertModularForms.Analytic.Components
public import Lib.HilbertModularForms.Eisenstein.QExpData
public import Lib.HilbertModularForms.FiniteDim.Sturm
import Mathlib.Tactic.TypeStar

/-!
# Adelic and classical cusp labels, normalized constant terms, and `C_{p,k}(𝔫, B)`

Defines `BorelPlus`, `AdelicCusp`, `CuspRep`, the cusp ideals `cuspB`/`cuspA`/`cuspC`/
`cuspLevelIdeal`, cusp subsets `CInftySet`/`C0Set`/`CuspPUnram`/`JSet`/`JSetCompl`, normalized
constant terms `normConstTerm`/`normConstTermAdelic`, and the constant-term module `C_pkSpace`/
`C_pkChar` (Dasgupta–Kakde 2021, §3; Silliman 2024, §§4–5).
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F]

/-! ### Upper-triangular `B⁺(F)` and adelic cusps `AdelicCusp F 𝔫` -/

/-- The Borel subgroup `B⁺(F) = {[[a, b], [0, d]] ∈ GL₂⁺(F)}` of `GL₂(F)`. -/
def BorelPlus (F : Type*) [Field F] [NumberField F] : Subgroup (GL (Fin 2) F) where
  carrier := {b | b ∈ GL2Plus F ∧ (b : Matrix (Fin 2) (Fin 2) F) 1 0 = 0}
  one_mem' := ⟨one_mem _, by simp⟩
  mul_mem' {b₁ b₂} h₁ h₂ := ⟨mul_mem h₁.1 h₂.1, by simp [Matrix.mul_apply, Fin.sum_univ_two, h₁.2, h₂.2]⟩
  inv_mem' {b} hb := ⟨inv_mem hb.1, by
    have hinv : (↑b⁻¹ : Matrix (Fin 2) (Fin 2) F) = (↑b.det⁻¹ : F) • (b : Matrix (Fin 2) (Fin 2) F).adjugate := by
      rw [Matrix.coe_units_inv, Matrix.inv_def, ← Matrix.GeneralLinearGroup.val_det_apply, Ring.inverse_unit]
    simp [hinv, Matrix.adjugate_fin_two, hb.2]⟩

@[simp] theorem mem_BorelPlus_iff {b : GL (Fin 2) F} :
    b ∈ BorelPlus F ↔ b ∈ GL2Plus F ∧ (b : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := Iff.rfl

/-- Double-coset equivalence `g₁ ~ g₂ ↔ ∃ b ∈ B⁺(F), u ∈ K₁(𝔫), g₂ = diagEmb b * g₁ * u`. -/
def adelicCuspSetoid (F : Type*) [Field F] [NumberField F] (𝔫 : (Ideal (𝓞 F))⁰) :
    Setoid (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) where
  r g₁ g₂ := ∃ b ∈ BorelPlus F, ∃ u ∈ K1 𝔫, g₂ = diagEmb b * g₁ * u
  iseqv :=
    { refl := fun g ↦ ⟨1, one_mem _, 1, one_mem _, by simp⟩
      symm := fun ⟨b, hb, u, hu, h⟩ ↦ ⟨b⁻¹, inv_mem hb, u⁻¹, inv_mem hu, by rw [h, map_inv]; group⟩
      trans := fun ⟨b₁, hb₁, u₁, hu₁, h₁⟩ ⟨b₂, hb₂, u₂, hu₂, h₂⟩ ↦
        ⟨b₂ * b₁, mul_mem hb₂ hb₁, u₁ * u₂, mul_mem hu₁ hu₂, by rw [h₂, h₁, map_mul]; group⟩ }
/-- The set of adelic cusps `B⁺(F) \ GL₂(𝔸ᶠ) / K₁(𝔫)` at level `𝔫`. -/
abbrev AdelicCusp (F : Type*) [Field F] [NumberField F] (𝔫 : (Ideal (𝓞 F))⁰) : Type _ :=
  Quotient (adelicCuspSetoid F 𝔫)
/-- Quotient projection `GL₂(𝔸ᶠ) → AdelicCusp F 𝔫`. -/
def mkAdelicCusp (𝔫 : (Ideal (𝓞 F))⁰) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : AdelicCusp F 𝔫 :=
  Quotient.mk (adelicCuspSetoid F 𝔫) g

/-! ### Classical cusp representatives `CuspRep F` and DK21 ideals `𝔞_𝒜, 𝔟_𝒜, ℭ_𝒜` -/

/-- A classical cusp representative `𝒜 = (A, λ)` with `A ∈ GL₂⁺(F)` and `λ ∈ Cl⁺(F)` (DK21 §3). -/
structure CuspRep (F : Type*) [Field F] [NumberField F] where
  mat : GL (Fin 2) F
  det_pos : mat ∈ GL2Plus F
  cl : NarrowClassGroup F

/-- Top-left entry `a` of `𝒜.mat`. -/
def CuspRep.a (𝒜 : CuspRep F) : F := (𝒜.mat : Matrix (Fin 2) (Fin 2) F) 0 0
/-- Bottom-left entry `c` of `𝒜.mat`. -/
def CuspRep.c (𝒜 : CuspRep F) : F := (𝒜.mat : Matrix (Fin 2) (Fin 2) F) 1 0
/-- Standard `∞`-cusp representative `(1, λ)` on component `λ ∈ Cl⁺(F)`. -/
def stdInftyCuspRep (cl : NarrowClassGroup F) : CuspRep F := ⟨1, one_mem _, cl⟩
/-- Adelic matrix `diagEmb A⁻¹ * componentRep P λ ∈ GL₂(𝔸ᶠ)` representing `𝒜 = (A, λ)`. -/
def cuspRepToGL (P : PolarizationData F) (𝒜 : CuspRep F) : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] :=
  diagEmb 𝒜.mat⁻¹ * componentRep P 𝒜.cl
/-- Adelic cusp class `[𝒜] ∈ AdelicCusp F 𝔫` represented by `𝒜`. -/
def CuspRep.toCusp (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (𝒜 : CuspRep F) : AdelicCusp F 𝔫 :=
  mkAdelicCusp 𝔫 (cuspRepToGL P 𝒜)
/-- Standard `∞`-cusp `[1, λ] ∈ AdelicCusp F 𝔫` on component `λ`. -/
def stdInftyCusp (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (cl : NarrowClassGroup F) : AdelicCusp F 𝔫 :=
  (stdInftyCuspRep cl).toCusp P 𝔫
/-- Classical cusp representative `𝒜 = (γ⁻¹, λ)` from `componentDecomp P 𝔫 g`. -/
def cuspRepOfGL (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : CuspRep F :=
  ⟨(componentDecomp P 𝔫 g).2.1⁻¹, inv_mem (componentDecomp_spec P 𝔫 g).1, (componentDecomp P 𝔫 g).1⟩

theorem cuspRepOfGL_toCusp (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    (cuspRepOfGL P 𝔫 g).toCusp P 𝔫 = mkAdelicCusp 𝔫 g := by
  obtain ⟨_, hu, hg⟩ := componentDecomp_spec P 𝔫 g
  exact Quotient.sound ⟨1, one_mem _, (componentDecomp P 𝔫 g).2.2, hu, by simpa [cuspRepToGL, cuspRepOfGL] using hg⟩

/-- Fractional ideal `𝔟_𝒜 = a 𝓞_F + c (t_λ 𝔡)⁻¹` of a cusp representative `𝒜` (DK21 (5)). -/
def cuspB (P : PolarizationData F) (𝒜 : CuspRep F) : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  Units.mk0 (FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜.a ⊔
      FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜.c * (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F))
    (fun h0 ↦ by
      have ha0 : 𝒜.a = 0 := FractionalIdeal.spanSingleton_eq_zero_iff.mp (le_antisymm (le_sup_left.trans h0.le) bot_le)
      have hc0 : 𝒜.c = 0 := FractionalIdeal.spanSingleton_eq_zero_iff.mp <|
        (mul_eq_zero.mp (le_antisymm (le_sup_right.trans h0.le) bot_le)).resolve_right (Units.ne_zero _)
      exact 𝒜.mat.det.ne_zero <| by
        rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
        change 𝒜.a * _ - _ * 𝒜.c = 0; simp [ha0, hc0])

/-- Integral ideal `𝔞_𝒜 = a 𝔟_𝒜⁻¹ ⊆ 𝓞_F` (DK21 (6)); equals `⊥` when `a = 0`. -/
def cuspA (P : PolarizationData F) (𝒜 : CuspRep F) : Ideal (𝓞 F) :=
  Submodule.comap (Algebra.linearMap (𝓞 F) F) ((FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜.a *
    ((cuspB P 𝒜)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F)
/-- Integral ideal `ℭ_𝒜 = c (t_λ 𝔡 𝔟_𝒜)⁻¹ ⊆ 𝓞_F` (DK21 (6)); equals `⊥` when `c = 0`. -/
def cuspC (P : PolarizationData F) (𝒜 : CuspRep F) : Ideal (𝓞 F) :=
  Submodule.comap (Algebra.linearMap (𝓞 F) F) ((FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜.c *
    (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) *
    ((cuspB P 𝒜)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F)
/-- Level invariant `𝔪_𝒜 = gcd(ℭ_𝒜, 𝔫) = ℭ_𝒜 + 𝔫` as a nonzero integral ideal (DK21 (7)). -/
def cuspLevelIdeal (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (𝒜 : CuspRep F) : (Ideal (𝓞 F))⁰ :=
  ⟨cuspC P 𝒜 ⊔ 𝔫.1, mem_nonZeroDivisors_of_ne_zero fun h ↦ by
    have hbot : cuspC P 𝒜 ⊔ 𝔫.1 = ⊥ := by simpa [Ideal.zero_eq_bot] using h
    exact nonZeroDivisors.ne_zero 𝔫.2 (by rw [Ideal.zero_eq_bot]; exact le_antisymm (le_sup_right.trans hbot.le) bot_le)⟩

/-! ### Adelic cusp subsets `C_∞(𝔞, 𝔫)`, `C_0(𝔞, 𝔫)`, `CuspPUnram p 𝔫`, `JSet` -/

/-- `(i, 0)`-entry of `g⁻¹` at finite place `v`. -/
def invCol (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (i : Fin 2) (v : HeightOneSpectrum (𝓞 F)) :
    v.adicCompletion F := ((↑g⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i 0) v

/-- Local valuation predicate on `GL₂(𝔸ᶠ)` cutting out `C_∞(𝔞, 𝔫)`. -/
def cuspInftyPred (𝔞 𝔫 : (Ideal (𝓞 F))⁰) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 F), Valued.v (invCol g 1 v) ≤
    WithZero.exp (-((min ((narrowRayModulus 𝔞).exponent v) ((narrowRayModulus 𝔫).exponent v) : ℕ) : ℤ)) *
      max (Valued.v (invCol g 0 v)) (Valued.v (invCol g 1 v))

/-- Local valuation predicate on `GL₂(𝔸ᶠ)` cutting out `C_0(𝔞, 𝔫)`. -/
def cuspZeroPred (𝔞 𝔫 : (Ideal (𝓞 F))⁰) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔞.1 → v.asIdeal ∣ 𝔫.1 →
    Valued.v (invCol g 0 v) ≤ Valued.v (invCol g 1 v)

private theorem invCol_mul_left_borel {b : GL (Fin 2) F} (hb : b ∈ BorelPlus F)
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (i : Fin 2) (v : HeightOneSpectrum (𝓞 F)) :
    invCol (diagEmb b * g) i v =
      invCol g i v * algebraMap F (v.adicCompletion F) ((↑b⁻¹ : Matrix (Fin 2) (Fin 2) F) 0 0) := by
  have hm : (↑(diagEmb b * g)⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
      (↑g⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) * (↑(diagEmb b⁻¹) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) := by
    rw [mul_inv_rev, ← map_inv]; rfl
  have h0 : ((↑(diagEmb b⁻¹) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0) v = 0 := by
    change (algebraMap F 𝔸ᶠ[𝓞 F, F] ((↑b⁻¹ : Matrix (Fin 2) (Fin 2) F) 1 0)) v = 0
    rw [(inv_mem hb).2, map_zero]; rfl
  change (((↑(diagEmb b * g)⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i 0) v) = _
  rw [hm, Matrix.mul_apply, Fin.sum_univ_two]
  change invCol g i v * _ + _ * ((↑(diagEmb b⁻¹) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0) v = _
  rw [h0, mul_zero, add_zero]; rfl

private theorem val_K1_le_one {𝔫 : (Ideal (𝓞 F))⁰} {u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    (hu : u ∈ K1 𝔫) (i j : Fin 2) (v : HeightOneSpectrum (𝓞 F)) :
    Valued.v (((u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j) v) ≤ 1 :=
  (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mp (mem_integralAdeles.mp ((mem_level1_iff.mp hu).1 i j) v)

private theorem val_K1_10_le {𝔫 : (Ideal (𝓞 F))⁰} {u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    (hu : u ∈ K1 𝔫) (v : HeightOneSpectrum (𝓞 F)) :
    Valued.v (((u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0) v) ≤
      WithZero.exp (-((narrowRayModulus 𝔫).exponent v : ℤ)) :=
  valued_le_of_mem_completedIdeal (Ideal.le_of_dvd ((narrowRayModulus 𝔫).pow_exponent_dvd_finitePart v))
    (mem_level1_iff.mp hu).2.2.1

private theorem invCol_mul_right (h w : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (i : Fin 2) (v : HeightOneSpectrum (𝓞 F)) :
    invCol (h * w) i v =
      (((↑w⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i 0) v) * invCol h 0 v +
      (((↑w⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i 1) v) * invCol h 1 v := by
  have hm : (↑(h * w)⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
      (↑w⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) * (↑h⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) := by rw [mul_inv_rev]; rfl
  change (((↑(h * w)⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i 0) v) = _
  rw [hm, Matrix.mul_apply, Fin.sum_univ_two]; rfl

private theorem max_invCol_mul_K1 {𝔫 : (Ideal (𝓞 F))⁰} {u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    (hu : u ∈ K1 𝔫) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (v : HeightOneSpectrum (𝓞 F)) :
    max (Valued.v (invCol (g * u) 0 v)) (Valued.v (invCol (g * u) 1 v)) =
      max (Valued.v (invCol g 0 v)) (Valued.v (invCol g 1 v)) := by
  have hle : ∀ (h : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) {w : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}, w ∈ K1 𝔫 →
      max (Valued.v (invCol (h * w) 0 v)) (Valued.v (invCol (h * w) 1 v)) ≤
        max (Valued.v (invCol h 0 v)) (Valued.v (invCol h 1 v)) := fun h {w} hw ↦ by
    refine max_le ?_ ?_ <;> (
      rw [invCol_mul_right]; refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · rw [map_mul]; exact (mul_le_of_le_one_left' (val_K1_le_one (inv_mem hw) _ 0 v)).trans (le_max_left _ _)
      · rw [map_mul]; exact (mul_le_of_le_one_left' (val_K1_le_one (inv_mem hw) _ 1 v)).trans (le_max_right _ _))
  exact le_antisymm (hle g hu) (by simpa using hle (g * u) (inv_mem hu))

theorem cuspInftyPred_of_equiv {𝔞 𝔫 : (Ideal (𝓞 F))⁰} {g₁ g₂ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    (h : (adelicCuspSetoid F 𝔫).r g₁ g₂) : cuspInftyPred 𝔞 𝔫 g₁ ↔ cuspInftyPred 𝔞 𝔫 g₂ := by
  have himp : ∀ {x₁ x₂ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}, (adelicCuspSetoid F 𝔫).r x₁ x₂ →
      cuspInftyPred 𝔞 𝔫 x₁ → cuspInftyPred 𝔞 𝔫 x₂ := by
    rintro x₁ x₂ ⟨b, hb, u, hu, rfl⟩ hx₁ v
    set e : ℕ := min ((narrowRayModulus 𝔞).exponent v) ((narrowRayModulus 𝔫).exponent v)
    set s := Valued.v (algebraMap F (v.adicCompletion F) ((↑b⁻¹ : Matrix (Fin 2) (Fin 2) F) 0 0))
    have hxb : Valued.v (invCol (diagEmb b * x₁) 1 v) ≤ WithZero.exp (-(e : ℤ)) *
        max (Valued.v (invCol (diagEmb b * x₁) 0 v)) (Valued.v (invCol (diagEmb b * x₁) 1 v)) := by
      rw [invCol_mul_left_borel hb x₁ 0 v, invCol_mul_left_borel hb x₁ 1 v, map_mul, map_mul]
      have hmr : max (Valued.v (invCol x₁ 0 v)) (Valued.v (invCol x₁ 1 v)) * s ≤
          max (Valued.v (invCol x₁ 0 v) * s) (Valued.v (invCol x₁ 1 v) * s) := by
        rcases le_total (Valued.v (invCol x₁ 0 v)) (Valued.v (invCol x₁ 1 v)) with hle | hle
        · rw [max_eq_right hle]; exact le_max_right _ _
        · rw [max_eq_left hle]; exact le_max_left _ _
      exact (mul_le_mul_of_nonneg_right (hx₁ v) zero_le).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hmr zero_le)
    change Valued.v (invCol (diagEmb b * x₁ * u) 1 v) ≤ WithZero.exp (-(e : ℤ)) *
      max (Valued.v (invCol (diagEmb b * x₁ * u) 0 v)) (Valued.v (invCol (diagEmb b * x₁ * u) 1 v))
    rw [max_invCol_mul_K1 hu (diagEmb b * x₁) v, invCol_mul_right]
    have hexp : WithZero.exp (-((narrowRayModulus 𝔫).exponent v : ℤ)) ≤ WithZero.exp (-(e : ℤ)) :=
      WithZero.exp_le_exp.mpr (by omega)
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul]; exact mul_le_mul' ((val_K1_10_le (inv_mem hu) v).trans hexp) (le_max_left _ _)
    · rw [map_mul]; exact (mul_le_of_le_one_left' (val_K1_le_one (inv_mem hu) 1 1 v)).trans hxb
  exact ⟨himp h, himp ((adelicCuspSetoid F 𝔫).iseqv.symm h)⟩

theorem cuspZeroPred_of_equiv {𝔞 𝔫 : (Ideal (𝓞 F))⁰} {g₁ g₂ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    (h : (adelicCuspSetoid F 𝔫).r g₁ g₂) : cuspZeroPred 𝔞 𝔫 g₁ ↔ cuspZeroPred 𝔞 𝔫 g₂ := by
  have himp : ∀ {x₁ x₂ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}, (adelicCuspSetoid F 𝔫).r x₁ x₂ →
      cuspZeroPred 𝔞 𝔫 x₁ → cuspZeroPred 𝔞 𝔫 x₂ := by
    rintro x₁ x₂ ⟨b, hb, u, hu, rfl⟩ hx₁ v hv𝔞 hv𝔫
    set x := invCol (diagEmb b * x₁) 0 v; set y := invCol (diagEmb b * x₁) 1 v
    have hxy : Valued.v x ≤ Valued.v y := by
      dsimp only [x, y]; rw [invCol_mul_left_borel hb x₁ 0 v, invCol_mul_left_borel hb x₁ 1 v,
        map_mul, map_mul]; exact mul_le_mul_of_nonneg_right (hx₁ v hv𝔞 hv𝔫) zero_le
    have hy0 : y ≠ 0 := fun hy ↦ by
      have hx0 : x = 0 := (Valued.v).zero_iff.mp (le_antisymm (by simpa [hy] using hxy) zero_le)
      have hdet0 : ((↑(diagEmb b * x₁)⁻¹.det : 𝔸ᶠ[𝓞 F, F]) v) = 0 := by
        rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
        change x * _ - _ * y = 0; simp [hx0, hy]
      exact coe_units_apply_ne_zero (diagEmb b * x₁)⁻¹.det v hdet0
    have hpos : 0 < (narrowRayModulus 𝔫).exponent v :=
      Modulus.exponent_pos_of_mem_support ((Modulus.mem_support_iff _ v).mpr hv𝔫)
    have hexp_lt : WithZero.exp (-((narrowRayModulus 𝔫).exponent v : ℤ)) < 1 := by
      rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by omega)
    have hu10_lt : Valued.v (((↑u⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0) v) < 1 :=
      (val_K1_10_le (inv_mem hu) v).trans_lt hexp_lt
    have hu11_eq : Valued.v (((↑u⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1) v) = 1 := by
      have hsub : Valued.v ((((↑u⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1) v) - 1) < 1 :=
        (valued_le_of_mem_completedIdeal (Ideal.le_of_dvd ((narrowRayModulus 𝔫).pow_exponent_dvd_finitePart v))
          (mem_level1_iff.mp (inv_mem hu)).2.2.2).trans_lt hexp_lt
      have heq := (Valued.v).map_add_of_distinct_val (show Valued.v
        ((((↑u⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1) v) - 1) ≠ Valued.v (1 : v.adicCompletion F)
        by rw [map_one]; exact hsub.ne)
      rw [sub_add_cancel, map_one, max_eq_right hsub.le] at heq; exact heq
    have hy' : Valued.v (invCol (diagEmb b * x₁ * u) 1 v) = Valued.v y := by
      rw [invCol_mul_right]
      have hlt : Valued.v ((((↑u⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0) v) * x) <
          Valued.v ((((↑u⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1) v) * y) := by
        rw [map_mul, map_mul, hu11_eq, one_mul]
        exact (mul_le_mul_of_nonneg_left hxy zero_le).trans_lt <|
          by simpa using mul_lt_mul_of_pos_right hu10_lt ((Valued.v).pos_iff.mpr hy0)
      have heq := (Valued.v).map_add_of_distinct_val hlt.ne
      rw [max_eq_right hlt.le, map_mul, hu11_eq, one_mul] at heq; exact heq
    have hmax := max_invCol_mul_K1 hu (diagEmb b * x₁) v
    rw [hy', max_eq_right hxy] at hmax; rw [hy']; exact (le_max_left _ _).trans hmax.le
  exact ⟨himp h, himp ((adelicCuspSetoid F 𝔫).iseqv.symm h)⟩

/-- Cusp subset `C_∞(𝔞, 𝔫) ⊆ AdelicCusp F 𝔫` (DK21 §3: `gcd(𝔞, 𝔫) ∣ ℭ_𝒜`). -/
def CInftySet (𝔞 𝔫 : (Ideal (𝓞 F))⁰) : Set (AdelicCusp F 𝔫) :=
  {C | Quotient.lift (cuspInftyPred 𝔞 𝔫) (fun _ _ h ↦ propext (cuspInftyPred_of_equiv h)) C}
/-- Cusp subset `C_0(𝔞, 𝔫) ⊆ AdelicCusp F 𝔫` (DK21 §3: `gcd(ℭ_𝒜, 𝔞, 𝔫) = 1`). -/
def C0Set (𝔞 𝔫 : (Ideal (𝓞 F))⁰) : Set (AdelicCusp F 𝔫) :=
  {C | Quotient.lift (cuspZeroPred 𝔞 𝔫) (fun _ _ h ↦ propext (cuspZeroPred_of_equiv h)) C}
/-- The `p`-part `𝔓 = gcd(p^∞, 𝔫)` of a level `𝔫`. -/
def pPartIdeal (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) : (Ideal (𝓞 F))⁰ :=
  open Classical in ∏ v ∈ (narrowRayModulus 𝔫).support.filter (fun v ↦ (p : 𝓞 F) ∈ v.asIdeal),
    primeIdeal0 v ^ (narrowRayModulus 𝔫).exponent v
/-- The set `C_∞(𝔓, 𝔫)` of `p`-unramified cusps at level `𝔫` (DK21 §5, Silliman §4). -/
def CuspPUnram (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) : Set (AdelicCusp F 𝔫) := CInftySet (pPartIdeal p 𝔫) 𝔫
/-- Prime divisors `𝔮 ∣ 𝔪` with `[𝒜] ∈ C_0(𝔮, 𝔫)` (DK21 Def. 4.3, DK23 Def. 8.3). -/
def JSet (P : PolarizationData F) (𝔫 𝔪 : (Ideal (𝓞 F))⁰) (𝒜 : CuspRep F) : Finset (HeightOneSpectrum (𝓞 F)) :=
  open Classical in (narrowRayModulus 𝔪).support.filter fun v ↦ 𝒜.toCusp P 𝔫 ∈ C0Set (primeIdeal0 v) 𝔫
/-- Prime divisors `𝔮 ∣ 𝔪` with `[𝒜] ∈ C_∞(𝔮, 𝔫)` (DK21 Def. 4.3, DK23 Def. 8.3). -/
def JSetCompl (P : PolarizationData F) (𝔫 𝔪 : (Ideal (𝓞 F))⁰) (𝒜 : CuspRep F) : Finset (HeightOneSpectrum (𝓞 F)) :=
  open Classical in (narrowRayModulus 𝔪).support.filter fun v ↦ 𝒜.toCusp P 𝔫 ∈ CInftySet (primeIdeal0 v) 𝔫

theorem stdInftyCusp_mem_CInftySet (P : PolarizationData F) (𝔞 𝔫 : (Ideal (𝓞 F))⁰)
    (cl : NarrowClassGroup F) : stdInftyCusp P 𝔫 cl ∈ CInftySet 𝔞 𝔫 := by
  intro v
  have hinv : (cuspRepToGL P (stdInftyCuspRep cl))⁻¹ = diagGL (P.ϖ cl)⁻¹ 1 := by
    apply inv_eq_of_mul_eq_one_right
    simp only [cuspRepToGL, stdInftyCuspRep, inv_one, map_one, one_mul, componentRep, diagGL, ← map_mul]
    convert map_one (TauCeti.diagGL (k := 𝔸ᶠ[𝓞 F, F]) (ι := Fin 2)); ext i; fin_cases i <;> simp
  have h10 : invCol (cuspRepToGL P (stdInftyCuspRep cl)) 1 v = 0 := by
    change ((↑(cuspRepToGL P (stdInftyCuspRep cl))⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0) v = 0
    rw [hinv]; simp [diagGL]
  change Valued.v (invCol (cuspRepToGL P (stdInftyCuspRep cl)) 1 v) ≤ _
  rw [h10, map_zero]; exact zero_le

theorem stdInftyCusp_mem_CuspPUnram (P : PolarizationData F) (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (cl : NarrowClassGroup F) : stdInftyCusp P 𝔫 cl ∈ CuspPUnram p 𝔫 :=
  stdInftyCusp_mem_CInftySet P (pPartIdeal p 𝔫) 𝔫 cl

/-! ### Normalized constant terms `normConstTerm` and `C_{p,k}(𝔫, B)` -/

section TotallyReal
variable [NumberField.IsTotallyReal F]

/-- DK-normalized constant term `c_𝒜(0, f)` at a classical cusp representative `𝒜 = (A, λ)`. -/
def normConstTerm (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (f : AdelicFn F) (𝒜 : CuspRep F) : ℂ :=
  fourierCoeff (cuspPeriodIdeal 𝔫 (cuspRepToGL P 𝒜)) (fun z ↦ f z (cuspRepToGL P 𝒜)) 0 *
    normFactor P k 𝒜.cl * ((((FractionalIdeal.absNorm (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
      (-(k : ℝ)) : ℝ) : ℂ) * detNormFactor k 𝒜.mat
/-- Adelic normalized constant term `c_g(0, f)` evaluated via `cuspRepOfGL`. -/
def normConstTermAdelic (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (f : AdelicFn F) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : ℂ := normConstTerm P k 𝔫 f (cuspRepOfGL P 𝔫 g)
/-- Total `p`-unramified constant-term evaluation map `AdelicFn F → (GL₂(𝔸ᶠ) → ℂ)`. -/
def constTermMap (P : PolarizationData F) (p : ℕ) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (f : AdelicFn F) : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ :=
  open Classical in fun g ↦ if mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫 then normConstTermAdelic P k 𝔫 f g else 0
end TotallyReal

/-- Borel sign character `b ↦ sgn(N_{F/ℚ}(b_{1,1}))^k` in any ring `B` (`= 1` in char `2`). -/
def borelSign (k : ℤ) (B : Type*) [Ring B] (b : GL (Fin 2) F) : B :=
  open Classical in if Even k ∨ 0 < Algebra.norm ℚ ((b : Matrix (Fin 2) (Fin 2) F) 1 1) then 1 else -1
/-- Diamond operator `S(𝔞)` on cusp-valued functions `GL₂(𝔸ᶠ) → B`. -/
def diamondCusp (𝔫 : (Ideal (𝓞 F))⁰) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫))
    (B : Type*) [CommRing B] : (GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → B) →ₗ[B] (GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → B) where
  toFun φ g := φ (g * scalarGL (primeToIdele 𝔫 𝔞))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- Constant-term module `C_{p,k}(𝔫, B)` of `B`-valued functions on `p`-unramified cusps. -/
def C_pkSpace (p : ℕ) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) (B : Type*) [CommRing B] :
    Submodule B (GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → B) where
  carrier := {φ | (∀ g, mkAdelicCusp 𝔫 g ∉ CuspPUnram p 𝔫 → φ g = 0) ∧
    (∀ g, ∀ u ∈ K1 𝔫, φ (g * u) = φ g) ∧
    (∀ g, ∀ b ∈ BorelPlus F, φ (diagEmb b * g) = borelSign k B b * φ g)}
  zero_mem' := ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ by simp⟩
  add_mem' {φ₁ φ₂} h₁ h₂ :=
    ⟨fun g hg ↦ by simp [h₁.1 g hg, h₂.1 g hg], fun g u hu ↦ by simp [h₁.2.1 g u hu, h₂.2.1 g u hu],
     fun g b hb ↦ by simp [h₁.2.2 g b hb, h₂.2.2 g b hb, mul_add]⟩
  smul_mem' r {φ} h :=
    ⟨fun g hg ↦ by simp [h.1 g hg], fun g u hu ↦ by simp [h.2.1 g u hu],
     fun g b hb ↦ by simp [h.2.2 g b hb]; ring⟩
/-- The `ψ`-isotypic constant-term submodule `C_{p,k}(𝔫, B, ψ) ≤ C_{p,k}(𝔫, B)`. -/
def C_pkChar (p : ℕ) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) (B : Type*) [CommRing B]
    (ψ : NarrowRayClassGroup 𝔫 →* Bˣ) : Submodule B (GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → B) :=
  C_pkSpace p k 𝔫 B ⊓ ⨅ 𝔞 : idealsPrimeTo (narrowRayModulus 𝔫),
    LinearMap.ker (diamondCusp 𝔫 𝔞 B - (ψ (rayClassMk (narrowRayModulus 𝔫) 𝔞) : B) • LinearMap.id)
/-- Base change `C_{p,k}(𝔫, B) → C_{p,k}(𝔫, B')` along `f : B →+* B'`. -/
theorem C_pkSpace_map {p : ℕ} {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {B B' : Type*}
    [CommRing B] [CommRing B'] (f : B →+* B') {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → B}
    (hφ : φ ∈ C_pkSpace p k 𝔫 B) : (f ∘ φ) ∈ C_pkSpace p k 𝔫 B' := by
  refine ⟨fun g hg ↦ by simp [hφ.1 g hg], fun g u hu ↦ by simp [hφ.2.1 g u hu], fun g b hb ↦ ?_⟩
  simp only [Function.comp_apply, hφ.2.2 g b hb, map_mul]; congr 1; unfold borelSign; split_ifs <;> simp

end Lib.HilbertModularForms
