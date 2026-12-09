module

public import Lib.HilbertModularForms.Analytic.Forms
public import Lib.HilbertModularForms.Analytic.FourierTorus
import Lib.HilbertModularForms.Analytic.Components
import Lib.HilbertModularForms.Analytic.FourierExpansion
import Mathlib.Tactic.TypeStar

/-!
# Formal `q`-expansions, DK normalization, Cauchy product, and `q`-expansion principle

Defines `QExpansion F A := ((Ideal (𝓞 F))⁰ → A) × (NarrowClassGroup F → A)` (DK §7.2.4,
eqs. (90)–(91)), base change `QExpansion.map` / `QExpansion.mapSemilinear`, DK's normalized
`q`-expansion `qExp` / `qExpLinear`, the `A`-bilinear Cauchy product `QExpansion.mul`, the
`q`-expansion principle at `∞` (`qExp_injOn`), product compatibility (`qExp_mulFn`), and
canonicity (`qExp_independent_of_P`, Risk R3).
-/

@[expose] public section

noncomputable section

open Complex NumberField NumberField.InfinitePlace
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F]

/-- Formal `q`-expansions over `A`: `(c(𝔪), c_λ(0))` (DK §7.2.4). -/
abbrev QExpansion (F : Type*) [Field F] [NumberField F] (A : Type*) : Type _ :=
  ((Ideal (𝓞 F))⁰ → A) × (NarrowClassGroup F → A)

namespace QExpansion

/-- Non-constant coefficients `c(𝔪)`. -/
def coeff {A : Type*} (c : QExpansion F A) : (Ideal (𝓞 F))⁰ → A := c.1

/-- Constant terms `c_λ(0)` at the `∞`-cusps indexed by `Cl⁺(F)`. -/
def const {A : Type*} (c : QExpansion F A) : NarrowClassGroup F → A := c.2

/-- Base change of a formal `q`-expansion along a ring homomorphism `φ : A →+* B`. -/
def map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) :
    QExpansion F A →+ QExpansion F B where
  toFun c := (fun 𝔪 ↦ φ (c.1 𝔪), fun cl ↦ φ (c.2 cl))
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp

/-- Base change of a formal `q`-expansion as a `φ`-semilinear map. -/
def mapSemilinear {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) :
    QExpansion F A →ₛₗ[φ] QExpansion F B where
  toFun := map φ
  map_add' := (map φ).map_add
  map_smul' _ _ := by ext <;> simp [map]

@[simp] theorem map_coeff {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (c : QExpansion F A) (𝔪 : (Ideal (𝓞 F))⁰) : (map φ c).coeff 𝔪 = φ (c.coeff 𝔪) := rfl

@[simp] theorem map_const {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (c : QExpansion F A) (cl : NarrowClassGroup F) : (map φ c).const cl = φ (c.const cl) := rfl

@[simp] theorem mapSemilinear_apply {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (c : QExpansion F A) : mapSemilinear φ c = map φ c := rfl

theorem map_comp {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (ψ : B →+* C) (φ : A →+* B) (c : QExpansion F A) :
    map (ψ.comp φ) c = map ψ (map φ c) := rfl

end QExpansion

/-- Narrow class `λ_𝔪 = [𝔪]⁻¹` attached to a nonzero integral ideal `𝔪` (DK §7.2.4). -/
def posGeneratorClass (𝔪 : (Ideal (𝓞 F))⁰) : NarrowClassGroup F :=
  (NarrowClassGroup.mk0 𝔪)⁻¹

/-- Chosen totally positive generator `b_𝔪 ∈ t_{λ_𝔪}` of `𝔪 · t_{λ_𝔪}` (DK §7.2.4). -/
def posGenerator (P : PolarizationData F) (𝔪 : (Ideal (𝓞 F))⁰) : F :=
  Classical.epsilon fun b : F ↦
    NumberField.IsTotallyPositive b ∧
      FractionalIdeal.spanSingleton (𝓞 F)⁰ b =
        (𝔪.1 : FractionalIdeal (𝓞 F)⁰ F) * (P.t (posGeneratorClass 𝔪) : FractionalIdeal (𝓞 F)⁰ F)

/-- Nonzero integral ideal `(b) t_c⁻¹` attached to a nonzero element `b ∈ t_c`. -/
def idealOfPosElem (P : PolarizationData F) (c : NarrowClassGroup F) (b : F) : (Ideal (𝓞 F))⁰ :=
  Classical.epsilon fun 𝔪 : (Ideal (𝓞 F))⁰ ↦
    (𝔪.1 : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ b * ((P.t c)⁻¹ : FractionalIdeal (𝓞 F)⁰ F)

/-- DK's norm normalization factor `(N t_c)^{-k/2}` (DK eqs. (90)–(91)). -/
def normFactor (P : PolarizationData F) (k : ℤ) (c : NarrowClassGroup F) : ℂ :=
  ((((FractionalIdeal.absNorm (P.t c : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
    (-(k : ℝ) / 2) : ℝ) : ℂ)

section TotallyReal

variable [NumberField.IsTotallyReal F]

/-- Dasgupta–Kakde's normalized `q`-expansion map (DK eqs. (90)–(91)). -/
def qExp (P : PolarizationData F) (k : ℤ) (f : AdelicFn F) : QExpansion F ℂ :=
  (fun 𝔪 ↦ fourierCoeff (periodIdeal P (posGeneratorClass 𝔪))
      (component P (posGeneratorClass 𝔪) f) (posGenerator P 𝔪) *
      normFactor P k (posGeneratorClass 𝔪),
   fun c ↦ fourierCoeff (periodIdeal P c) (component P c f) 0 * normFactor P k c)

/-- The DK `q`-expansion map on `holomorphicSubmodule` as a `ℂ`-linear map. -/
def qExpLinear (P : PolarizationData F) (k : ℤ) :
    holomorphicSubmodule (F := F) →ₗ[ℂ] QExpansion F ℂ where
  toFun f := qExp P k f.1
  map_add' f g := Prod.ext
    (funext fun 𝔪 ↦ by
      have h := fourierCoeff_add (periodIdeal P (posGeneratorClass 𝔪))
        (show IsHolomorphic (component P (posGeneratorClass 𝔪) f.1) from f.2 _)
        (show IsHolomorphic (component P (posGeneratorClass 𝔪) g.1) from g.2 _) (posGenerator P 𝔪)
      change fourierCoeff _ (component P _ f.1 + component P _ g.1) _ * _ = _
      rw [h, add_mul]; rfl)
    (funext fun cl ↦ by
      have h := fourierCoeff_add (periodIdeal P cl)
        (show IsHolomorphic (component P cl f.1) from f.2 _)
        (show IsHolomorphic (component P cl g.1) from g.2 _) 0
      change fourierCoeff _ (component P _ f.1 + component P _ g.1) _ * _ = _
      rw [h, add_mul]; rfl)
  map_smul' a f := Prod.ext
    (funext fun 𝔪 ↦ by
      change fourierCoeff _ (a • component P _ f.1) _ * _ = a * _
      rw [fourierCoeff_smul, mul_assoc]; rfl)
    (funext fun cl ↦ by
      change fourierCoeff _ (a • component P _ f.1) _ * _ = a * _
      rw [fourierCoeff_smul, mul_assoc]; rfl)

/-- Finiteness of totally positive decompositions `b₁ + b₂ = b` in a fractional ideal `I`. -/
theorem finite_pos_split (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (b : F) :
    {b₁ : F | b₁ ∈ (I : FractionalIdeal (𝓞 F)⁰ F) ∧
      NumberField.IsTotallyPositive b₁ ∧ NumberField.IsTotallyPositive (b - b₁)}.Finite := by
  obtain ⟨d, hd0, hdmem⟩ := I.val.2
  have hd : (d : F) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hd0
  let B : ℝ := ∑ w : InfinitePlace F, |realEmb w (d : F)| * |realEmb w b|
  refine ((Embeddings.finite_of_norm_le F ℂ B).preimage (mul_right_injective₀ hd).injOn).subset ?_
  rintro b₁ ⟨hb₁I, hb₁pos, hsubpos⟩
  refine ⟨?_, fun φ ↦ ?_⟩
  · change IsIntegral ℤ ((d : F) * b₁)
    obtain ⟨a, ha⟩ := hdmem b₁ hb₁I
    rw [← Algebra.smul_def, ← ha]
    exact NumberField.RingOfIntegers.isIntegral_coe a
  · change ‖φ ((d : F) * b₁)‖ ≤ B
    let w : InfinitePlace F := InfinitePlace.mk φ
    have hnorm (x : F) : ‖φ x‖ = |realEmb w x| := by
      change w x = _; rw [← norm_embedding_of_isReal (IsTotallyReal.isReal w), Real.norm_eq_abs]; rfl
    have h1 : 0 < realEmb w b₁ := NumberField.isTotallyPositive_iff.mp hb₁pos w (IsTotallyReal.isReal w)
    have h2 : 0 < realEmb w (b - b₁) := NumberField.isTotallyPositive_iff.mp hsubpos w (IsTotallyReal.isReal w)
    rw [map_sub, sub_pos] at h2
    rw [map_mul, norm_mul, hnorm, hnorm]
    exact (mul_le_mul_of_nonneg_left
      (by rw [abs_of_pos h1, abs_of_pos (h1.trans h2)]; exact h2.le) (abs_nonneg _)).trans
      (Finset.single_le_sum (f := fun w' : InfinitePlace F ↦ |realEmb w' (d : F)| * |realEmb w' b|)
        (fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ w))

/-- Finite set of totally positive splits `b₁ ∈ t_{λ_𝔪}` with `b_𝔪 - b₁ ≫ 0`. -/
def posSplits (P : PolarizationData F) (𝔪 : (Ideal (𝓞 F))⁰) : Finset F :=
  (finite_pos_split (P.t (posGeneratorClass 𝔪)) (posGenerator P 𝔪)).toFinset

/-- Cauchy product of formal `q`-expansions over an arbitrary commutative ring `A`, in DK
normalization. -/
def QExpansion.mul (P : PolarizationData F) {A : Type*} [CommRing A] :
    QExpansion F A →ₗ[A] QExpansion F A →ₗ[A] QExpansion F A :=
  LinearMap.mk₂ A
    (fun f g ↦
      (fun 𝔪 ↦
          let c := posGeneratorClass 𝔪
          let b := posGenerator P 𝔪
          f.const c * g.coeff 𝔪 + f.coeff 𝔪 * g.const c +
            ∑ b₁ ∈ posSplits P 𝔪,
              f.coeff (idealOfPosElem P c b₁) * g.coeff (idealOfPosElem P c (b - b₁)),
       fun c ↦ f.const c * g.const c))
    (fun f₁ f₂ g ↦ Prod.ext
      (funext fun 𝔪 ↦ by simp only [QExpansion.coeff, QExpansion.const, Prod.fst_add, Prod.snd_add,
        Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring)
      (funext fun _ ↦ by simp only [QExpansion.const, Prod.snd_add, Pi.add_apply, add_mul]))
    (fun a f g ↦ Prod.ext
      (funext fun 𝔪 ↦ by
        simp only [QExpansion.coeff, QExpansion.const, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
          smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring)
      (funext fun _ ↦ by simp only [QExpansion.const, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; ring))
    (fun f g₁ g₂ ↦ Prod.ext
      (funext fun 𝔪 ↦ by simp only [QExpansion.coeff, QExpansion.const, Prod.fst_add, Prod.snd_add,
        Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring)
      (funext fun _ ↦ by simp only [QExpansion.const, Prod.snd_add, Pi.add_apply, mul_add]))
    (fun a f g ↦ Prod.ext
      (funext fun 𝔪 ↦ by
        simp only [QExpansion.coeff, QExpansion.const, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
          smul_eq_mul, mul_left_comm _ a, ← Finset.mul_sum]; ring)
      (funext fun _ ↦ by simp only [QExpansion.const, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; ring))

/-! ### Main theorems -/

theorem posGenerator_spec (P : PolarizationData F) (𝔪 : (Ideal (𝓞 F))⁰) :
    NumberField.IsTotallyPositive (posGenerator P 𝔪) ∧ FractionalIdeal.spanSingleton (𝓞 F)⁰ (posGenerator P 𝔪) = (𝔪.1 : FractionalIdeal (𝓞 F)⁰ F) * (P.t (posGeneratorClass 𝔪) : FractionalIdeal (𝓞 F)⁰ F) := by
  let _ := ‹NumberField.IsTotallyReal F›
  refine Classical.epsilon_spec (p := fun b : F ↦ NumberField.IsTotallyPositive b ∧ FractionalIdeal.spanSingleton (𝓞 F)⁰ b = (𝔪.1 : FractionalIdeal (𝓞 F)⁰ F) * (P.t (posGeneratorClass 𝔪) : FractionalIdeal (𝓞 F)⁰ F)) ?_
  have h1 : NarrowClassGroup.mk (FractionalIdeal.mk0 F 𝔪 * P.t (posGeneratorClass 𝔪)) = 1 := by rw [map_mul, NarrowClassGroup.mk_mk0, P.mk_t, posGeneratorClass, mul_inv_cancel]
  obtain ⟨b, hbpos, hb⟩ := NumberField.mem_narrowPrincipalSubgroup.mp (NarrowClassGroup.mk_eq_one_iff.mp h1); exact ⟨b, hbpos, by simpa [coe_toPrincipalIdeal, FractionalIdeal.coe_mk0] using congrArg Units.val hb⟩

theorem idealOfPosElem_spec (P : PolarizationData F) (c : NarrowClassGroup F) {b : F} (hb : b ∈ (P.t c : FractionalIdeal (𝓞 F)⁰ F)) (hb0 : b ≠ 0) :
    ((idealOfPosElem P c b).1 : FractionalIdeal (𝓞 F)⁰ F) = FractionalIdeal.spanSingleton (𝓞 F)⁰ b * ((P.t c)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) := by
  let _ := ‹NumberField.IsTotallyReal F›
  refine Classical.epsilon_spec (p := fun 𝔪 : (Ideal (𝓞 F))⁰ ↦ (𝔪.1 : FractionalIdeal (𝓞 F)⁰ F) = FractionalIdeal.spanSingleton (𝓞 F)⁰ b * ((P.t c)⁻¹ : FractionalIdeal (𝓞 F)⁰ F)) ?_
  set J : FractionalIdeal (𝓞 F)⁰ F := FractionalIdeal.spanSingleton (𝓞 F)⁰ b * ((P.t c)⁻¹ : FractionalIdeal (𝓞 F)⁰ F)
  have hJle : J ≤ 1 := (mul_le_mul_of_nonneg_right (FractionalIdeal.spanSingleton_le_iff_mem.mpr hb) zero_le).trans_eq (by rw [← Units.val_inv_eq_inv_val, ← Units.val_mul, mul_inv_cancel, Units.val_one])
  let 𝔪₀ : Ideal (𝓞 F) := Submodule.comap (Algebra.linearMap (𝓞 F) F) (J : Submodule (𝓞 F) F)
  have h𝔪₀ : (𝔪₀ : FractionalIdeal (𝓞 F)⁰ F) = J := FractionalIdeal.ext fun x ↦ by rw [FractionalIdeal.mem_coeIdeal]; refine ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ?_⟩; obtain ⟨a, ha⟩ := Submodule.mem_one.mp (by simpa using hJle hx); exact ⟨a, show Algebra.linearMap (𝓞 F) F a ∈ (J : Submodule (𝓞 F) F) from by rwa [Algebra.linearMap_apply, ha], ha⟩
  have hJ0 : J ≠ 0 := mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hb0) (inv_ne_zero (Units.ne_zero (P.t c)))
  exact ⟨⟨𝔪₀, mem_nonZeroDivisors_iff_ne_zero.mpr fun h ↦ hJ0 (by rw [← h𝔪₀, h]; rfl)⟩, h𝔪₀⟩
theorem QExpansion.map_mul (P : PolarizationData F) {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (f g : QExpansion F A) : QExpansion.map φ (QExpansion.mul P f g) = QExpansion.mul P (QExpansion.map φ f) (QExpansion.map φ g) := by ext <;> simp [QExpansion.mul, QExpansion.map, QExpansion.coeff, QExpansion.const]
private theorem normFactor_pos (P : PolarizationData F) (c : NarrowClassGroup F) : (0 : ℝ) < FractionalIdeal.absNorm (P.t c : FractionalIdeal (𝓞 F)⁰ F) := by let _ := ‹NumberField.IsTotallyReal F›; exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _) (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero (P.t c))))
private theorem isPeriodic_component (P : PolarizationData F) {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫)) (c : NarrowClassGroup F) : IsPeriodic (periodIdeal P c) (component P c f) := fun β hβ z ↦ by have h := component_slash_eq P hf ((unipotentAdd_mem_Gamma_iff P 𝔫 c β).mpr hβ); change slash k (Matrix.GeneralLinearGroup.upperRightHom β) (component P c f) = _ at h; exact (slash_upperRightHom k β (component P c f) z).symm.trans (congrFun h z)
private theorem slash_diagGLF_one (k : ℤ) {α : Fˣ} (hα : NumberField.IsTotallyPositive (α : F)) (φ : HilbertHalfSpace F → ℂ) (z : HilbertHalfSpace F) : slash k (diagGLF α 1) φ z = ((((Algebra.norm ℚ (α : F) : ℚ) : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) * φ (diagGLF α 1 • z) := by
  have hdet : (diagGLF α 1).det = α := Units.ext <| by simp [diagGLF]
  have hnorm : detNormFactor k (diagGLF α 1) = ((((Algebra.norm ℚ (α : F) : ℚ) : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) := by rw [detNormFactor, hdet, abs_of_pos (by exact_mod_cast NumberField.norm_pos_of_isTotallyPositive α.ne_zero hα)]
  have hdenom (w : InfinitePlace F) : UpperHalfPlane.denom (toGLReal w (diagGLF α 1)) (z w) = 1 := by simp [UpperHalfPlane.denom, toGLReal, diagGLF, TauCeti.diagGL_apply]
  simp [slash, automorphyFactor, hnorm, hdenom]

private theorem unitInvariant_component (P : PolarizationData F) {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫)) (c : NarrowClassGroup F) {ε : (𝓞 F)ˣ} (hε : ε ∈ NumberField.totallyPositiveIntegerUnits (K := F)) (z : HilbertHalfSpace F) :
    component P c f (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε) 1 • z) = component P c f z := by
  have hεpos := NumberField.mem_totallyPositiveIntegerUnits.mp hε; have hnorm : Algebra.norm ℚ ((Units.map (algebraMap (𝓞 F) F).toMonoidHom ε : Fˣ) : F) = 1 := by simpa [← Algebra.coe_norm_int] using Units.norm_eq_one_of_isTotallyPositive ε hεpos
  have h := congrFun (component_slash_eq P hf (diag_unit_mem_Gamma P 𝔫 c hε)) z; rwa [slash_diagGLF_one k hεpos, hnorm, Rat.cast_one, Real.one_rpow, Complex.ofReal_one, one_mul] at h

private theorem fourierCoeff_eq_of_spanSingleton_eq {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {φ : HilbertHalfSpace F → ℂ} (hhol : IsHolomorphic φ) (hper : IsPeriodic I φ) (hunit : ∀ ε ∈ NumberField.totallyPositiveIntegerUnits (K := F), ∀ z, φ (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε) 1 • z) = φ z) {b₁ b₂ : F} (hb₁ : NumberField.IsTotallyPositive b₁) (hb₂ : NumberField.IsTotallyPositive b₂) (hsp : FractionalIdeal.spanSingleton (𝓞 F)⁰ b₁ = FractionalIdeal.spanSingleton (𝓞 F)⁰ b₂) : fourierCoeff I φ b₁ = fourierCoeff I φ b₂ := by
  obtain ⟨u, hu⟩ := FractionalIdeal.spanSingleton_eq_spanSingleton.mp hsp; have hu' : ((u : 𝓞 F) : F) * b₁ = b₂ := by simpa [Units.smul_def, Algebra.smul_def] using hu
  have hupos : u ∈ NumberField.totallyPositiveIntegerUnits (K := F) := by rw [NumberField.mem_totallyPositiveIntegerUnits, NumberField.isTotallyPositive_iff]; intro w hw; have h2 := NumberField.isTotallyPositive_iff.mp hb₂ w hw; rw [← hu', map_mul] at h2; exact pos_of_mul_pos_left h2 (NumberField.isTotallyPositive_iff.mp hb₁ w hw).le
  rw [← hu']; exact (fourierCoeff_unit_mul hhol hper hupos (hunit u hupos) b₁).symm

private theorem fourierCoeff_pos_eq_qExp (P : PolarizationData F) {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫)) (c : NarrowClassGroup F) {b : F} (hb : b ∈ (P.t c : FractionalIdeal (𝓞 F)⁰ F)) (hbpos : NumberField.IsTotallyPositive b) :
    posGeneratorClass (idealOfPosElem P c b) = c ∧ fourierCoeff (periodIdeal P c) (component P c f) b * normFactor P k c = (qExp P k f).1 (idealOfPosElem P c b) := by
  have hb0 : b ≠ 0 := fun h ↦ by have := NumberField.isTotallyPositive_iff.mp hbpos (Classical.arbitrary _) (IsTotallyReal.isReal _); simp [h] at this
  set 𝔪 := idealOfPosElem P c b; have hspec := idealOfPosElem_spec P c hb hb0
  have hc : posGeneratorClass 𝔪 = c := by
    have hmk : NarrowClassGroup.mk0 𝔪 = c⁻¹ := by rw [← NarrowClassGroup.mk_mk0]; have hunit : FractionalIdeal.mk0 F 𝔪 = toPrincipalIdeal (𝓞 F) F (Units.mk0 b hb0) * (P.t c)⁻¹ := Units.ext (by simpa [FractionalIdeal.coe_mk0, coe_toPrincipalIdeal] using hspec); rw [hunit, map_mul, map_inv, P.mk_t, ← NarrowClassGroup.mkPrincipal_apply, NarrowClassGroup.mkPrincipal_eq_one_of_isTotallyPositive hbpos, one_mul]
    simp [posGeneratorClass, hmk]
  have hgen := posGenerator_spec P 𝔪; have hsp : FractionalIdeal.spanSingleton (𝓞 F)⁰ b = FractionalIdeal.spanSingleton (𝓞 F)⁰ (posGenerator P 𝔪) := by rw [hgen.2, hc, hspec, mul_assoc, ← Units.val_inv_eq_inv_val, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
  exact ⟨hc, by simp only [qExp, hc, fourierCoeff_eq_of_spanSingleton_eq (component_isHolomorphic P c hf) (isPeriodic_component P hf c) (fun _ hε ↦ unitInvariant_component P hf c hε) hbpos hgen.1 hsp]⟩

/-- The `q`-expansion principle at `∞`: a modular form in `M_k(K₁(𝔫))` is uniquely determined by
its DK `q`-expansion. -/
theorem qExp_injOn (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) : Set.InjOn (qExp P k) (ModularForms k (K1 𝔫) : Set (AdelicFn F)) := by
  intro f hf g hg hfg; have hsub := (ModularForms k (K1 𝔫)).sub_mem hf hg; have hq0 : qExp P k (f - g) = 0 := by simpa [qExpLinear, hfg] using (qExpLinear P k).map_sub ⟨f, ModularForms_le_holomorphic k (K1 𝔫) hf⟩ ⟨g, ModularForms_le_holomorphic k (K1 𝔫) hg⟩
  have hnf (c) : normFactor P k c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (normFactor_pos P c) _).ne'
  refine sub_eq_zero.mp (component_injective P k 𝔫 hsub (ModularForms k (K1 𝔫)).zero_mem (funext fun c ↦ eq_zero_of_fourierCoeff_eq_zero (component_isHolomorphic P c hsub) (isPeriodic_component P hsub c) (component_isBigO P c hsub) (fun _ hε ↦ unitInvariant_component P hsub c hε) fun b hb ↦ ?_))
  rcases hb with rfl | hbpos
  · exact (mul_eq_zero.mp (congrFun (congrArg Prod.snd hq0) c)).resolve_right (hnf c)
  · by_cases hmem : b ∈ FractionalIdeal.dual ℤ ℚ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)
    · rw [dual_periodIdeal] at hmem; have hq := (fourierCoeff_pos_eq_qExp P hsub c hmem hbpos).2; rw [hq0] at hq; exact (mul_eq_zero.mp hq).resolve_right (hnf c)
    · exact fourierCoeff_eq_zero_of_not_mem_dual (component_isHolomorphic P c hsub) (isPeriodic_component P hsub c) hmem

open Classical in
private theorem integral_unitCube_eF (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {d : F} (hd : d ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)) : (∫ t in unitCube I, eF d (realLinComb I t)) = if d = 0 then 1 else 0 := by
  have htrace (x : F) : (Algebra.trace ℚ F x : ℝ) = ∑ w : InfinitePlace F, realEmb w x := by
    have hC : ((Algebra.trace ℚ F x : ℚ) : ℂ) = ((∑ w : InfinitePlace F, realEmb w x : ℝ) : ℂ) := by
      rw [← eq_ratCast (algebraMap ℚ ℂ) (Algebra.trace ℚ F x), _root_.trace_eq_sum_embeddings (L := F) ℂ (x := x), ← Fintype.sum_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ : F →+* ℂ ↦ φ x) (fun σ : F →ₐ[ℚ] ℂ ↦ σ x) (fun _ ↦ rfl), ← Finset.sum_fiberwise Finset.univ InfinitePlace.mk (fun φ : F →+* ℂ ↦ φ x), Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_; have hcard : (Finset.univ.filter fun φ : F →+* ℂ ↦ InfinitePlace.mk φ = w).card = 1 := by rw [InfinitePlace.card_filter_mk_eq, IsTotallyReal.mult_eq]
      have hmem : w.embedding ∈ Finset.univ.filter fun φ : F →+* ℂ ↦ InfinitePlace.mk φ = w := by simp [InfinitePlace.mk_embedding]
      rw [Finset.eq_singleton_iff_unique_mem.mpr ⟨hmem, fun y hy ↦ Finset.card_le_one.mp hcard.le y hy _ hmem⟩, Finset.sum_singleton, ← InfinitePlace.embedding_of_isReal_apply (IsTotallyReal.isReal w)]; rfl
    exact_mod_cast hC
  split_ifs with hd0
  · subst hd0; have he0 : ∀ t, eF (0 : F) (realLinComb I t) = 1 := (fun t ↦ by simp [eF])
    simp_rw [he0, MeasureTheory.setIntegral_const, Complex.real_smul, mul_one]; rw [unitCube, MeasureTheory.Measure.real_def, MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi, Finset.prod_eq_one (fun _ _ ↦ by rw [Real.volume_Icc]; norm_num), ENNReal.toReal_one, Complex.ofReal_one]
  · have hd' : d ∈ Submodule.traceDual ℤ ℚ (I : Submodule (𝓞 F) F) := by simp only [FractionalIdeal.dual, Units.ne_zero I, ↓reduceDIte] at hd; exact hd
    let b := NumberField.basisOfFractionalIdeal F I; choose m hm using fun j ↦ Submodule.mem_traceDual.mp hd' (b j) ((NumberField.mem_span_basisOfFractionalIdeal F).mp (Submodule.subset_span ⟨j, rfl⟩))
    obtain ⟨j₀, hj₀⟩ : ∃ j₀, m j₀ ≠ 0 := by by_contra! hall; exact hd0 ((_root_.traceForm_nondegenerate ℚ F).1 d fun x ↦ by rw [← b.sum_repr x, map_sum]; exact Finset.sum_eq_zero fun j _ ↦ by simp [← hm j, hall j])
    let f₀ (j) (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m j : ℂ) * (x : ℂ))
    have hfac (t : _) : eF d (realLinComb I t) = (Real.exp (-2 * Real.pi * ∑ w : InfinitePlace F, realEmb w d) : ℂ) * ∏ j, f₀ j (t j) := by
      rw [show (Real.exp (-2 * Real.pi * ∑ w : InfinitePlace F, realEmb w d) : ℂ) = Complex.exp (-2 * Real.pi * ∑ w : InfinitePlace F, (realEmb w d : ℂ)) by push_cast; rfl, eF, ← Complex.exp_sum, ← Complex.exp_add]; congr 1
      have htr (j) : ∑ w : InfinitePlace F, (realEmb w d : ℂ) * (realEmb w (b j) : ℂ) = (m j : ℂ) := by have : ∑ w : InfinitePlace F, realEmb w (d * b j) = (m j : ℝ) := (by rw [← htrace]; exact_mod_cast (hm j).symm); simpa [← Complex.ofReal_mul, ← Complex.ofReal_sum] using congrArg Complex.ofReal this
      have hrearr : ∑ w : InfinitePlace F, (realEmb w d : ℂ) * (realLinComb I t w : ℂ) = (∑ j, (m j : ℂ) * (t j : ℂ)) + Complex.I * ∑ w : InfinitePlace F, (realEmb w d : ℂ) := by
        simp only [realLinComb, UpperHalfPlane.coe_vadd, Complex.ofReal_sum, Complex.ofReal_mul]
        calc ∑ w : InfinitePlace F, (realEmb w d : ℂ) * ((∑ j, (t j : ℂ) * (realEmb w (b j) : ℂ)) + Complex.I) = (∑ w, ∑ j, (t j : ℂ) * ((realEmb w d : ℂ) * (realEmb w (b j) : ℂ))) + Complex.I * ∑ w, (realEmb w d : ℂ) := by simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]; congr 1 <;> [exact Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun j _ ↦ (by ring); exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
          _ = _ := by rw [Finset.sum_comm]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum, htr, mul_comm]
      have hII : 2 * (Real.pi : ℂ) * Complex.I * (Complex.I * ∑ w : InfinitePlace F, (realEmb w d : ℂ)) = -2 * (Real.pi : ℂ) * ∑ w : InfinitePlace F, (realEmb w d : ℂ) := by linear_combination (2 * (Real.pi : ℂ) * ∑ w : InfinitePlace F, (realEmb w d : ℂ)) * Complex.I_mul_I
      rw [hrearr, mul_add, hII, Finset.mul_sum, add_comm]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
    let μ₀ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1); have hpi : (MeasureTheory.volume.restrict (unitCube I)) = MeasureTheory.Measure.pi (fun _ ↦ μ₀) := by rw [unitCube, MeasureTheory.volume_pi, MeasureTheory.Measure.restrict_pi_pi]
    have hzero : ∫ x in Set.Icc (0 : ℝ) 1, f₀ j₀ x = 0 := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]; let c : ℂ := 2 * Real.pi * Complex.I * (m j₀ : ℂ); have hc0 : c ≠ 0 := by simp [c, Real.pi_ne_zero, hj₀]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ (((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c).cexp.div_const c).congr_deriv (by simp [f₀, c]; field_simp [Real.pi_ne_zero, hj₀])) (Continuous.intervalIntegrable (by unfold f₀; fun_prop) _ _)]
      have hexp : Complex.exp c = 1 := by simpa [c, mul_assoc, mul_comm, mul_left_comm] using Complex.exp_int_mul_two_pi_mul_I (m j₀)
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, Complex.exp_zero, hexp, sub_self]
    let : Unique {j // j = j₀} := ⟨⟨⟨j₀, rfl⟩⟩, fun ⟨_, hj⟩ ↦ Subtype.ext hj⟩
    have h1 : (∫ a : {j // j = j₀} → ℝ, f₀ j₀ (a ⟨j₀, rfl⟩) ∂MeasureTheory.Measure.pi fun _ ↦ μ₀) = 0 := ((MeasureTheory.measurePreserving_piUnique (fun _ : {j // j = j₀} ↦ μ₀)).integral_comp' (f₀ j₀)).trans hzero
    have hprod : (∫ t in unitCube I, ∏ j, f₀ j (t j)) = 0 := by
      let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Module.Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F) ↦ ℝ) (· = j₀)
      have heq : (fun t ↦ ∏ j, f₀ j (t j)) = fun t ↦ f₀ j₀ ((e t).1 ⟨j₀, rfl⟩) * ∏ j : {j // j ≠ j₀}, f₀ j.1 ((e t).2 j) := funext fun t ↦ by rw [← Fintype.prod_subtype_mul_prod_subtype (· = j₀) fun j ↦ f₀ j (t j)]; congr 1; (convert Finset.prod_eq_single (⟨j₀, rfl⟩ : {j // j = j₀}) (fun x _ hx ↦ absurd (Subtype.ext x.2) hx) (fun h ↦ absurd (Finset.mem_univ _) h); rfl)
      rw [hpi, heq, (MeasureTheory.measurePreserving_piEquivPiSubtypeProd (fun _ ↦ μ₀) (· = j₀)).integral_comp' (fun y : _ × _ ↦ f₀ j₀ (y.1 ⟨j₀, rfl⟩) * ∏ j, f₀ j.1 (y.2 j)), MeasureTheory.integral_prod_mul (fun a : {j // j = j₀} → ℝ ↦ f₀ j₀ (a ⟨j₀, rfl⟩)) (fun b : {j // j ≠ j₀} → ℝ ↦ ∏ j, f₀ j.1 (b j))]; exact mul_eq_zero_of_left (by convert h1) _
    simp_rw [hfac, MeasureTheory.integral_const_mul, hprod, mul_zero]

open Classical in
private theorem fourierCoeff_mul_eq (P : PolarizationData F) {k₁ k₂ : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {f g : AdelicFn F} (hf : f ∈ ModularForms k₁ (K1 𝔫)) (hg : g ∈ ModularForms k₂ (K1 𝔫)) (c : NarrowClassGroup F) {b : F} (hb : b ∈ FractionalIdeal.dual ℤ ℚ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)) :
    fourierCoeff (periodIdeal P c) (component P c (mulFn f g)) b = ∑' p : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)} × {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)}, if p.1.1 + p.2.1 = b then fourierCoeff (periodIdeal P c) (component P c f) p.1.1 * fourierCoeff (periodIdeal P c) (component P c g) p.2.1 else 0 := by
  let I := periodIdeal P c; let D := {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)}
  have : Countable F := Countable.of_equiv _ (Module.finBasis ℚ F).equivFun.toEquiv.symm; let z₀ : HilbertHalfSpace F := realLinComb I 0
  have hsum_f := (hasSum_fourier (component_isHolomorphic P c hf) (isPeriodic_component P hf c) (component_isBigO P c hf) (fun _ hε ↦ unitInvariant_component P hf c hε) z₀).summable.norm
  have hsum_g := (hasSum_fourier (component_isHolomorphic P c hg) (isPeriodic_component P hg c) (component_isBigO P c hg) (fun _ hε ↦ unitInvariant_component P hg c hε) z₀).summable.norm
  let boundVal : D × D → ℝ := fun p ↦ ‖fourierCoeff I (component P c f) p.1.1 * eF p.1.1 z₀‖ * ‖fourierCoeff I (component P c g) p.2.1 * eF p.2.1 z₀‖ * ‖(eF b z₀)⁻¹‖
  let Fterm : D × D → (Module.Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F) → ℝ) → ℂ := fun p t ↦ fourierCoeff I (component P c f) p.1.1 * fourierCoeff I (component P c g) p.2.1 * eF (p.1.1 + p.2.1 - b) (realLinComb I t)
  have hnorm_eF (x : F) (t) : ‖eF x (realLinComb I t)‖ = Real.exp (-2 * Real.pi * ∑ w : InfinitePlace F, realEmb w x) := by simp only [eF, realLinComb, UpperHalfPlane.coe_vadd, Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.add_re, Complex.add_im, Finset.mul_sum]
  have heF_add (x y : F) (z) : eF (x + y) z = eF x z * eF y z := by simp [eF, map_add, add_mul, Finset.sum_add_distrib, mul_add, Complex.exp_add]
  have heF_inv (x : F) (z) : (eF x z)⁻¹ = eF (-x) z := by simp [eF, map_neg, neg_mul, Complex.exp_neg]
  have hhas : HasSum (fun p : D × D ↦ ∫ t in unitCube I, Fterm p t) (fourierCoeff I (component P c (mulFn f g)) b) := by
    rw [fourierCoeff_of_mem_dual _ hb]
    refine MeasureTheory.hasSum_integral_of_dominated_convergence (fun p _ ↦ boundVal p) (fun p ↦ (continuous_const.mul (continuous_comp_realLinComb (isHolomorphic_eF _))).aestronglyMeasurable)
      (fun p ↦ Filter.Eventually.of_forall fun t ↦ by simp only [Fterm, boundVal, z₀, sub_eq_add_neg, heF_add, ← heF_inv, norm_mul, norm_inv, hnorm_eF]; exact le_of_eq (by ring))
      (Filter.Eventually.of_forall fun _ ↦ (hsum_f.mul_of_nonneg hsum_g (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).mul_right _) ?_ (Filter.Eventually.of_forall fun t ↦ ?_)
    · have : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (unitCube I)) := ⟨by rw [MeasureTheory.Measure.restrict_apply_univ, unitCube, MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi, Finset.prod_eq_one (fun _ _ ↦ by rw [Real.volume_Icc]; norm_num)]; simp⟩; exact MeasureTheory.integrable_const _
    · have hf_t := hasSum_fourier (component_isHolomorphic P c hf) (isPeriodic_component P hf c) (component_isBigO P c hf) (fun _ hε ↦ unitInvariant_component P hf c hε) (realLinComb I t)
      have hg_t := hasSum_fourier (component_isHolomorphic P c hg) (isPeriodic_component P hg c) (component_isBigO P c hg) (fun _ hε ↦ unitInvariant_component P hg c hε) (realLinComb I t)
      have hsumm : Summable fun p : D × D ↦ (fourierCoeff I (component P c f) p.1.1 * eF p.1.1 (realLinComb I t)) * (fourierCoeff I (component P c g) p.2.1 * eF p.2.1 (realLinComb I t)) := Summable.of_norm_bounded (hf_t.summable.norm.mul_of_nonneg hg_t.summable.norm (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)) (fun p ↦ by rw [norm_mul])
      refine ((hf_t.mul hg_t hsumm).mul_right (eF b (realLinComb I t))⁻¹).congr_fun fun p ↦ ?_; simp only [Fterm, sub_eq_add_neg, heF_add, ← heF_inv]; ring
  rw [← hhas.tsum_eq]; refine tsum_congr fun p ↦ ?_; have hd := Submodule.sub_mem (FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) (Submodule.add_mem _ p.1.2 p.2.2) hb; simp only [Fterm, MeasureTheory.integral_const_mul, integral_unitCube_eF I hd, sub_eq_zero, I]; split_ifs <;> simp

/-- Compatibility of `qExp` with pointwise multiplication of modular forms. -/
theorem qExp_mulFn (P : PolarizationData F) {k₁ k₂ : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {f g : AdelicFn F} (hf : f ∈ ModularForms k₁ (K1 𝔫)) (hg : g ∈ ModularForms k₂ (K1 𝔫)) :
    qExp P (k₁ + k₂) (mulFn f g) = QExpansion.mul P (qExp P k₁ f) (qExp P k₂ g) := by
  classical
  have hnorm (c : NarrowClassGroup F) : normFactor P (k₁ + k₂) c = normFactor P k₁ c * normFactor P k₂ c := by simp only [normFactor, ← Complex.ofReal_mul]; congr 1; rw [← Real.rpow_add (normFactor_pos P c)]; congr 1; push_cast; ring
  have hsupp {k : ℤ} {h : AdelicFn F} (hh : h ∈ ModularForms k (K1 𝔫)) (c : NarrowClassGroup F) {x : F} (hx : fourierCoeff (periodIdeal P c) (component P c h) x ≠ 0) : x = 0 ∨ NumberField.IsTotallyPositive x := fourierCoeff_support_totallyPositive (component_isHolomorphic P c hh) (isPeriodic_component P hh c) (component_isBigO P c hh) (fun _ hε ↦ unitInvariant_component P hh c hε) hx
  have hpos_ne0 {x : F} (hx : NumberField.IsTotallyPositive x) : x ≠ 0 := fun h ↦ by have := NumberField.isTotallyPositive_iff.mp hx (Classical.arbitrary _) (IsTotallyReal.isReal _); simp [h] at this
  refine Prod.ext (funext fun 𝔪 ↦ ?_) (funext fun c ↦ ?_)
  · set c := posGeneratorClass 𝔪; set b := posGenerator P 𝔪; have hbpos := (posGenerator_spec P 𝔪).1
    have hbt : b ∈ (P.t c : FractionalIdeal (𝓞 F)⁰ F) := FractionalIdeal.spanSingleton_le_iff_mem.mp <| by rw [(posGenerator_spec P 𝔪).2]; simpa using mul_le_mul_of_nonneg_right (show (𝔪.1 : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 from fun _ hx ↦ FractionalIdeal.coeIdeal_le_one hx) zero_le
    have hbd : b ∈ FractionalIdeal.dual ℤ ℚ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) := by rwa [dual_periodIdeal]
    let D := {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)}; let p₀ : D × D := (⟨0, FractionalIdeal.zero_mem _⟩, ⟨b, hbd⟩); let p₁ : D × D := (⟨b, hbd⟩, ⟨0, FractionalIdeal.zero_mem _⟩)
    let sp (x : {x : F // x ∈ posSplits P 𝔪}) : D × D := (⟨x.1, (dual_periodIdeal P c).symm ▸ ((Set.Finite.mem_toFinset _).mp x.2).1⟩, ⟨b - x.1, (dual_periodIdeal P c).symm ▸ Submodule.sub_mem _ hbt ((Set.Finite.mem_toFinset _).mp x.2).1⟩)
    let S : Finset (D × D) := insert p₀ (insert p₁ ((posSplits P 𝔪).attach.image sp))
    have hts : (∑' p : D × D, if p.1.1 + p.2.1 = b then fourierCoeff (periodIdeal P c) (component P c f) p.1.1 * fourierCoeff (periodIdeal P c) (component P c g) p.2.1 else 0) = ∑ p ∈ S, if p.1.1 + p.2.1 = b then fourierCoeff (periodIdeal P c) (component P c f) p.1.1 * fourierCoeff (periodIdeal P c) (component P c g) p.2.1 else 0 := by
      refine tsum_eq_sum fun p hpS ↦ ?_; split_ifs with hxy; swap; · rfl
      by_contra hne; apply hpS; rcases hsupp hf c (mul_ne_zero_iff.mp hne).1 with hx0 | hxp
      · exact Finset.mem_insert.mpr (Or.inl (Prod.ext (Subtype.ext hx0) (Subtype.ext (show p.2.1 = b by simpa [hx0] using hxy))))
      · rcases hsupp hg c (mul_ne_zero_iff.mp hne).2 with hy0 | hyp
        · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl (Prod.ext (Subtype.ext (show p.1.1 = b by simpa [hy0] using hxy)) (Subtype.ext hy0))))
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨p.1.1, (Set.Finite.mem_toFinset _).mpr ⟨(dual_periodIdeal P c) ▸ p.1.2, hxp, by change NumberField.IsTotallyPositive (b - p.1.1); rwa [← hxy, add_sub_cancel_left]⟩⟩, Finset.mem_attach _ _, Prod.ext rfl (Subtype.ext (eq_sub_of_add_eq' hxy).symm)⟩))
    have hp₀ : p₀ ∉ insert p₁ ((posSplits P 𝔪).attach.image sp) := by simp only [Finset.mem_insert, Finset.mem_image, p₀, p₁, sp, Prod.ext_iff]; rintro (⟨h, _⟩ | ⟨⟨x, hx⟩, _, h, _⟩); exacts [hpos_ne0 hbpos (congrArg Subtype.val h).symm, hpos_ne0 ((Set.Finite.mem_toFinset _).mp hx).2.1 (by simpa using congrArg Subtype.val h)]
    have hp₁ : p₁ ∉ (posSplits P 𝔪).attach.image sp := by simp only [Finset.mem_image, p₁, sp, Prod.ext_iff]; rintro ⟨⟨x, hx⟩, _, _, h⟩; exact hpos_ne0 ((Set.Finite.mem_toFinset _).mp hx).2.2 (by simpa using congrArg Subtype.val h)
    change fourierCoeff (periodIdeal P c) (component P c (mulFn f g)) b * normFactor P (k₁ + k₂) c = (qExp P k₁ f).const c * (qExp P k₂ g).coeff 𝔪 + (qExp P k₁ f).coeff 𝔪 * (qExp P k₂ g).const c + ∑ b₁ ∈ posSplits P 𝔪, (qExp P k₁ f).coeff (idealOfPosElem P c b₁) * (qExp P k₂ g).coeff (idealOfPosElem P c (b - b₁))
    rw [fourierCoeff_mul_eq P hf hg c hbd, hts, Finset.sum_insert hp₀, Finset.sum_insert hp₁, Finset.sum_image (fun x _ y _ hxy ↦ Subtype.ext (congrArg (fun p : D × D ↦ p.1.1) hxy))]
    simp only [p₀, p₁, sp, zero_add, add_zero, add_sub_cancel, ite_true, hnorm c, add_mul, Finset.sum_mul]
    have hsum_eq : ∑ i ∈ (posSplits P 𝔪).attach, fourierCoeff (periodIdeal P c) (component P c f) i.1 * fourierCoeff (periodIdeal P c) (component P c g) (b - i.1) * (normFactor P k₁ c * normFactor P k₂ c) = ∑ b₁ ∈ posSplits P 𝔪, (qExp P k₁ f).coeff (idealOfPosElem P c b₁) * (qExp P k₂ g).coeff (idealOfPosElem P c (b - b₁)) := by
      rw [← Finset.sum_attach (posSplits P 𝔪) (fun b₁ ↦ (qExp P k₁ f).coeff (idealOfPosElem P c b₁) * (qExp P k₂ g).coeff (idealOfPosElem P c (b - b₁)))]
      refine Finset.sum_congr rfl fun x _ ↦ ?_; have hx' := (Set.Finite.mem_toFinset _).mp x.2; have hfx := fourierCoeff_pos_eq_qExp P hf c hx'.1 hx'.2.1; have hgx := fourierCoeff_pos_eq_qExp P hg c (Submodule.sub_mem _ hbt hx'.1) hx'.2.2; simp only [QExpansion.coeff, qExp] at hfx hgx ⊢; rw [← hfx.2, ← hgx.2]; ring
    rw [hsum_eq]; simp only [QExpansion.const, QExpansion.coeff, qExp]; ring
  · let D := {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)}; let z0 : D × D := (⟨0, FractionalIdeal.zero_mem _⟩, ⟨0, FractionalIdeal.zero_mem _⟩)
    have hts : (∑' p : D × D, if p.1.1 + p.2.1 = 0 then fourierCoeff (periodIdeal P c) (component P c f) p.1.1 * fourierCoeff (periodIdeal P c) (component P c g) p.2.1 else 0) = fourierCoeff (periodIdeal P c) (component P c f) 0 * fourierCoeff (periodIdeal P c) (component P c g) 0 := by
      rw [tsum_eq_sum (s := {z0}) fun p hp ↦ ?_, Finset.sum_singleton]; · simp [z0]
      split_ifs with hxy; swap; · rfl
      by_contra hne; apply hp; rw [Finset.mem_singleton]
      have hle {u : F} (hu : u = 0 ∨ NumberField.IsTotallyPositive u) (w : InfinitePlace F) : 0 ≤ realEmb w u := by rcases hu with rfl | hupos <;> [simp; exact (NumberField.isTotallyPositive_iff.mp hupos w (IsTotallyReal.isReal w)).le]
      have hx0 : p.1.1 = 0 := by
        rcases hsupp hf c (mul_ne_zero_iff.mp hne).1 with h | hpos; · exact h
        · exfalso; have w := Classical.arbitrary (InfinitePlace F); have h1 : 0 < realEmb w p.1.1 := NumberField.isTotallyPositive_iff.mp hpos w (IsTotallyReal.isReal w)
          have hw := congrArg (realEmb w) hxy; rw [map_add, map_zero] at hw; linarith [hle (hsupp hg c (mul_ne_zero_iff.mp hne).2) w]
      exact Prod.ext (Subtype.ext hx0) (Subtype.ext (show p.2.1 = z0.2.1 by simpa [z0, hx0] using hxy))
    change fourierCoeff (periodIdeal P c) (component P c (mulFn f g)) 0 * normFactor P (k₁ + k₂) c = (qExp P k₁ f).const c * (qExp P k₂ g).const c
    rw [fourierCoeff_mul_eq P hf hg c (FractionalIdeal.zero_mem _), hts, hnorm c]; simp only [QExpansion.const, qExp]; ring

/-- Canonicity (Risk R3): the DK-normalized `q`-expansion of a form in `M_k(K₁(𝔫))` is independent
of the choice of `PolarizationData`. -/
theorem qExp_independent_of_P (P₁ P₂ : PolarizationData F) {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫)) : qExp P₁ k f = qExp P₂ k f := by
  have hrel (c : NarrowClassGroup F) : ∃ α : Fˣ, NumberField.IsTotallyPositive (α : F) ∧ (P₂.t c : FractionalIdeal (𝓞 F)⁰ F) = FractionalIdeal.spanSingleton (𝓞 F)⁰ (α : F) * (P₁.t c : FractionalIdeal (𝓞 F)⁰ F) := by
    obtain ⟨z, hz, hzeq⟩ := NarrowClassGroup.mk_eq_mk_iff.mp (P₁.mk_t c |>.trans (P₂.mk_t c).symm); obtain ⟨α, hα, rfl⟩ := NumberField.mem_narrowPrincipalSubgroup.mp hz; exact ⟨α, hα, by simpa [coe_toPrincipalIdeal, mul_comm] using (congrArg Units.val hzeq).symm⟩
  have hmain (c : NarrowClassGroup F) (α : Fˣ) (hα : NumberField.IsTotallyPositive (α : F)) (hαt : (P₂.t c : FractionalIdeal (𝓞 F)⁰ F) = FractionalIdeal.spanSingleton (𝓞 F)⁰ (α : F) * (P₁.t c : FractionalIdeal (𝓞 F)⁰ F)) (b : F) :
      fourierCoeff (periodIdeal P₁ c) (component P₁ c f) ((α : F)⁻¹ * b) * normFactor P₁ k c = fourierCoeff (periodIdeal P₂ c) (component P₂ c f) b * normFactor P₂ k c := by
    have hIJ : (periodIdeal P₁ c : FractionalIdeal (𝓞 F)⁰ F) = FractionalIdeal.spanSingleton (𝓞 F)⁰ (α : F) * (periodIdeal P₂ c : FractionalIdeal (𝓞 F)⁰ F) := by
      simp only [periodIdeal, TauCeti.HilbertModular.coe_polarizationCoordinateIdeal]; rw [hαt, mul_inv, FractionalIdeal.spanSingleton_inv]
      calc (P₁.t c : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * FractionalIdeal.dual ℤ ℚ 1 = (FractionalIdeal.spanSingleton (𝓞 F)⁰ (α : F) * FractionalIdeal.spanSingleton (𝓞 F)⁰ (α : F)⁻¹) * ((P₁.t c : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * FractionalIdeal.dual ℤ ℚ 1) := by rw [← map_mul, mul_inv_cancel₀ α.ne_zero, map_one, one_mul]
        _ = _ := by ring
    let u0 := IsDedekindDomain.FiniteAdeleRing.unitEmbedding (𝓞 F) F α; let x := u0 * P₂.ϖ c; have hu : x⁻¹ * P₁.ϖ c ∈ IsDedekindDomain.FiniteAdeleRing.integralUnits (𝓞 F) F := by rw [← IsDedekindDomain.FiniteAdeleRing.ker_toFractionalIdeal, MonoidHom.mem_ker, map_mul, map_inv, map_mul, IsDedekindDomain.FiniteAdeleRing.toFractionalIdeal_unitEmbedding, P₁.toFractionalIdeal_ϖ, P₂.toFractionalIdeal_ϖ]; have hIJu : periodIdeal P₁ c = toPrincipalIdeal (𝓞 F) F α * periodIdeal P₂ c := Units.ext (by simpa [coe_toPrincipalIdeal] using hIJ); rw [← periodIdeal, ← periodIdeal, hIJu]; group
    have hrep : componentRep P₁ c = diagEmb (diagGLF α 1) * componentRep P₂ c * diagGL (x⁻¹ * P₁.ϖ c) 1 := by
      have h1 : diagEmb (diagGLF α 1) = diagGL u0 1 := by apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [diagEmb, diagGLF, diagGL, u0, IsDedekindDomain.FiniteAdeleRing.unitEmbedding]
      have hmul (u v : (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)ˣ) : diagGL u 1 * diagGL v 1 = diagGL (u * v) 1 := by apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [diagGL]
      rw [h1, componentRep, componentRep, hmul, hmul, show x * (x⁻¹ * P₁.ϖ c) = P₁.ϖ c from mul_inv_cancel_left x (P₁.ϖ c)]
    have hposα : (0 : ℝ) < Algebra.norm ℚ (α : F) := by exact_mod_cast NumberField.norm_pos_of_isTotallyPositive α.ne_zero hα
    have hcomp (z : HilbertHalfSpace F) : component P₁ c f (diagGLF α 1 • z) = ((((Algebra.norm ℚ (α : F) : ℚ) : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) * component P₂ c f z := by
      have hmem : diagGLF α 1 ∈ GL2Plus F := by rw [mem_GL2Plus_iff]; convert hα; simp [diagGLF]
      have h1 := apply_eq_slash_inv_component P₂ hf hmem (diagGL_mem_K1_of_mem_integralUnits 𝔫 hu) hrep (diagGLF α 1 • z); have hinv : (diagGLF α 1)⁻¹ = diagGLF α⁻¹ 1 := by apply inv_eq_of_mul_eq_one_left; apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [diagGLF]
      change component P₁ c f (diagGLF α 1 • z) = _ at h1; rw [h1, hinv, slash_diagGLF_one k (by rw [Units.val_inv_eq_inv_val]; exact hα.inv), ← mul_smul, ← hinv, inv_mul_cancel, one_smul, Units.val_inv_eq_inv_val, Algebra.norm_inv, Rat.cast_inv, Real.inv_rpow hposα.le, ← Real.rpow_neg hposα.le, neg_div]
    have hcomp' : (fun z ↦ component P₁ c f (diagGLF α 1 • z)) = ((((Algebra.norm ℚ (α : F) : ℚ) : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) • component P₂ c f := funext hcomp
    have hscale := fourierCoeff_scale_pos hα hIJ (component_isHolomorphic P₁ c hf) (isPeriodic_component P₁ hf c) b
    rw [hcomp', fourierCoeff_smul] at hscale; rw [← hscale, show ∀ x y z : ℂ, x * y * z = y * (x * z) from fun _ _ _ ↦ by ring]; congr 1; simp only [normFactor, ← Complex.ofReal_mul]; congr 1; rw [← Real.mul_rpow hposα.le (normFactor_pos P₁ c).le]; congr 1
    have hnorm := congrArg FractionalIdeal.absNorm hαt; rw [map_mul, FractionalIdeal.absNorm_span_singleton, abs_of_pos (by exact_mod_cast hposα)] at hnorm; push_cast [hnorm]; rfl
  refine Prod.ext (funext fun 𝔪 ↦ ?_) (funext fun c ↦ ?_)
  · set c := posGeneratorClass 𝔪; obtain ⟨α, hα, hαt⟩ := hrel c; have hgen1 := posGenerator_spec P₁ 𝔪; have hgen2 := posGenerator_spec P₂ 𝔪
    have hsp : FractionalIdeal.spanSingleton (𝓞 F)⁰ ((α : F)⁻¹ * posGenerator P₂ 𝔪) = FractionalIdeal.spanSingleton (𝓞 F)⁰ (posGenerator P₁ 𝔪) := by
      rw [map_mul (FractionalIdeal.spanSingleton (𝓞 F)⁰), hgen2.2, hαt, hgen1.2, mul_left_comm (𝔪.1 : FractionalIdeal (𝓞 F)⁰ F), ← mul_assoc, ← map_mul (FractionalIdeal.spanSingleton (𝓞 F)⁰), inv_mul_cancel₀ α.ne_zero, map_one, one_mul]
    have hcoeff := fourierCoeff_eq_of_spanSingleton_eq (component_isHolomorphic P₁ c hf) (isPeriodic_component P₁ hf c) (fun _ hε ↦ unitInvariant_component P₁ hf c hε) (hα.inv.mul hgen2.1) hgen1.1 hsp; simpa [qExp, c, hcoeff] using hmain c α hα hαt (posGenerator P₂ 𝔪)
  · obtain ⟨α, hα, hαt⟩ := hrel c; simpa [qExp] using hmain c α hα hαt 0

theorem const_eq_zero_of_mem_CuspForms (P : PolarizationData F) {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {f : AdelicFn F} (hf : f ∈ CuspForms k (K1 𝔫)) (c : NarrowClassGroup F) : (qExp P k f).const c = 0 := by
  have hfM := CuspForms_le_ModularForms k (K1 𝔫) hf; simp [QExpansion.const, qExp, (tendsto_atImInfty_iff_fourierCoeff_zero (component_isHolomorphic P c hfM) (isPeriodic_component P hfM c) (component_isBigO P c hfM) (fun _ hε ↦ unitInvariant_component P hfM c hε)).mp (component_tendsto_zero P c hf)]

end TotallyReal
end Lib.HilbertModularForms
