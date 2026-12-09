module

public import Lib.HilbertModularForms.Analytic.QExpansion
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtGAGA
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtGalL
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtQExpCompat
public import TauCeti.NumberTheory.NumberField.NarrowClassGroup.Finite
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.FormalQEmbed
import Mathlib.Algebra.Order.Star.Int
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Global Cyclotomic Base `K_glob` / `O_glob`, Uniform Weights `W_tot`, and Product Compatibility

1. Bundles `ep_fn cl` and `pkg_fn cl` across `cl : NarrowClassGroup F`.
2. Constructs `m_glob`, `K_glob := CyclotomicField m_glob ℚ`, `O_glob := 𝓞 K_glob`, embeddings
   `jK cl : K_ext (ep_fn cl) →ₐ[ℚ] K_glob`, `jO cl : O_ext (ep_fn cl) →+* O_glob`, and Galois
   restriction `resGal cl : Gal(K_glob/ℚ) →* Gal(K_ext (ep_fn cl)/ℚ)`.
3. Uniform shift weights `W₀`, `E_all`, `W_tot`, `d_cl`, rational `normFactor_rat` at even
   weights, and `anFun_ℂ_baseSectionC_mul` from `qOExt_mul`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsDedekindDomain NumberField
  NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry TensorProduct
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Classical nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section GlobalCyclotomic

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Unconditional extended parameters per narrow class component `cl`. -/
def ep_fn (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (cl : NarrowClassGroup F) :
    ExtParams P 𝔫 cl :=
  mkExtParams P 𝔫 cl

/-- Unconditional sheet package per narrow class component `cl`. -/
def pkg_fn (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (cl : NarrowClassGroup F) : ExtSheetPackage (ep_fn P 𝔫 cl) :=
  Classical.choice (exists_ext_sheet_lifts hF (ep_fn P 𝔫 cl))

/-- Global cyclotomic conductor divisible by every component conductor `m_ext (ep_fn P 𝔫 cl)`. -/
def m_glob (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) : ℕ :=
  letI : Fintype (NarrowClassGroup F) := Fintype.ofFinite (NarrowClassGroup F)
  ∏ cl : NarrowClassGroup F, m_ext (ep_fn P 𝔫 cl)

lemma m_glob_ne_zero (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) : m_glob P 𝔫 ≠ 0 := by
  dsimp only [m_glob]
  exact Finset.prod_ne_zero_iff.mpr fun cl _ ↦ m_ext_ne_zero (ep_fn P 𝔫 cl)

instance instNeZeroMGlob (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) : NeZero (m_glob P 𝔫) :=
  ⟨m_glob_ne_zero P 𝔫⟩

/-- Global cyclotomic field `K_glob P 𝔫 := ℚ(ζ_{m_glob P 𝔫})`. -/
abbrev K_glob (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) : Type :=
  CyclotomicField (m_glob P 𝔫) ℚ

/-- Global ring of integers `O_glob P 𝔫 := 𝓞 (K_glob P 𝔫)`. -/
abbrev O_glob (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) : Type := 𝓞 (K_glob P 𝔫)

/-- Complex embedding `ιK_glob P 𝔫 : K_glob P 𝔫 →+* ℂ`. -/
def ιK_glob (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) : K_glob P 𝔫 →+* ℂ :=
  (cyclotomicComplexAlgHom (m_glob P 𝔫)).toRingHom

/-- Complex embedding `ιO_glob P 𝔫 : O_glob P 𝔫 →+* ℂ`. -/
def ιO_glob (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) : O_glob P 𝔫 →+* ℂ :=
  (ιK_glob P 𝔫).comp (algebraMap (O_glob P 𝔫) (K_glob P 𝔫))

lemma hιK_glob (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) : Function.Injective (ιK_glob P 𝔫) :=
  (ιK_glob P 𝔫).injective

lemma hιO_glob (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) : Function.Injective (ιO_glob P 𝔫) :=
  (ιK_glob P 𝔫).injective.comp (IsFractionRing.injective (O_glob P 𝔫) (K_glob P 𝔫))

lemma exists_jK_component (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (cl : NarrowClassGroup F) :
    ∃ j : K_ext (ep_fn P 𝔫 cl) →ₐ[ℚ] K_glob P 𝔫,
      (ιK_glob P 𝔫).comp j.toRingHom = ιK_ext (ep_fn P 𝔫 cl) := by
  let ep := ep_fn P 𝔫 cl
  let : Fintype (NarrowClassGroup F) := Fintype.ofFinite (NarrowClassGroup F)
  have hm_cl : m_ext ep ∣ m_glob P 𝔫 := by
    dsimp only [m_glob]
    exact Finset.dvd_prod_of_mem (fun c ↦ m_ext (ep_fn P 𝔫 c)) (Finset.mem_univ cl)
  have : NeZero ((m_ext ep : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr (m_ext_ne_zero ep)⟩
  have : IsCyclotomicExtension {m_ext ep} ℚ (K_ext ep) :=
    CyclotomicField.isCyclotomicExtension (m_ext ep) ℚ
  obtain ⟨ζ_cl, hζ_cl⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot ℚ (K_ext ep)
    (Set.mem_singleton (m_ext ep)) (m_ext_ne_zero ep)
  have : NeZero ((m_glob P 𝔫 : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr (m_glob_ne_zero P 𝔫)⟩
  have : IsCyclotomicExtension {m_glob P 𝔫} ℚ (K_glob P 𝔫) :=
    CyclotomicField.isCyclotomicExtension (m_glob P 𝔫) ℚ
  obtain ⟨ζ_gl, hζ_gl⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot ℚ (K_glob P 𝔫)
    (Set.mem_singleton (m_glob P 𝔫)) (m_glob_ne_zero P 𝔫)
  have hζ_glC : IsPrimitiveRoot (ιK_glob P 𝔫 ζ_gl) (m_glob P 𝔫) :=
    hζ_gl.map_of_injective (ιK_glob P 𝔫).injective
  have hpow : (ιK_ext ep ζ_cl) ^ m_glob P 𝔫 = 1 := by
    obtain ⟨q, hq⟩ := hm_cl
    rw [hq, pow_mul, ← map_pow, hζ_cl.pow_eq_one, map_one, one_pow]
  obtain ⟨a, -, ha⟩ := hζ_glC.eq_pow_of_pow_eq_one hpow
  let ω : K_glob P 𝔫 := ζ_gl ^ a
  have hιω : ιK_glob P 𝔫 ω = ιK_ext ep ζ_cl := by simpa [ω, map_pow] using ha
  have hω_prim : IsPrimitiveRoot ω (m_ext ep) :=
    (hιω.symm ▸ hζ_cl.map_of_injective (ιK_ext ep).injective).of_map_of_injective
      (ιK_glob P 𝔫).injective
  let pb := hζ_cl.powerBasis ℚ
  have hroot : Polynomial.aeval ω (minpoly ℚ pb.gen) = 0 := by
    change Polynomial.aeval ω (minpoly ℚ ζ_cl) = 0
    rw [← hζ_cl.minpoly_eq_cyclotomic_of_irreducible
        (Polynomial.cyclotomic.irreducible_rat (Nat.pos_of_ne_zero (m_ext_ne_zero ep))),
      Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact hω_prim.isRoot_cyclotomic (Nat.pos_of_ne_zero (m_ext_ne_zero ep))
  let j : K_ext ep →ₐ[ℚ] K_glob P 𝔫 := pb.lift ω hroot
  refine ⟨j, congrArg AlgHom.toRingHom (pb.algHom_ext ?_ :
    (cyclotomicComplexAlgHom (m_glob P 𝔫)).comp j = cyclotomicComplexAlgHom (m_ext ep))⟩
  change ιK_glob P 𝔫 (j pb.gen) = ιK_ext ep pb.gen
  rw [pb.lift_gen]; exact hιω

/-- `ℚ`-algebra embedding `jK P 𝔫 cl : K_ext (ep_fn P 𝔫 cl) →ₐ[ℚ] K_glob P 𝔫` compatible
with the complex embeddings. -/
def jK (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (cl : NarrowClassGroup F) :
    K_ext (ep_fn P 𝔫 cl) →ₐ[ℚ] K_glob P 𝔫 :=
  (exists_jK_component P 𝔫 cl).choose

lemma ιK_glob_comp_jK (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (cl : NarrowClassGroup F) :
    (ιK_glob P 𝔫).comp (jK P 𝔫 cl).toRingHom = ιK_ext (ep_fn P 𝔫 cl) :=
  (exists_jK_component P 𝔫 cl).choose_spec

lemma ιK_glob_jK (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (cl : NarrowClassGroup F)
    (x : K_ext (ep_fn P 𝔫 cl)) :
    ιK_glob P 𝔫 (jK P 𝔫 cl x) = ιK_ext (ep_fn P 𝔫 cl) x :=
  congrArg (· x) (ιK_glob_comp_jK P 𝔫 cl)

/-- Ring-of-integers embedding `jO P 𝔫 cl : O_ext (ep_fn P 𝔫 cl) →+* O_glob P 𝔫`. -/
def jO (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (cl : NarrowClassGroup F) :
    O_ext (ep_fn P 𝔫 cl) →+* O_glob P 𝔫 where
  toFun x := ⟨jK P 𝔫 cl x.1, x.2.map ((jK P 𝔫 cl).restrictScalars ℤ)⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

lemma jO_coe (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (cl : NarrowClassGroup F)
    (x : O_ext (ep_fn P 𝔫 cl)) :
    ((jO P 𝔫 cl x : O_glob P 𝔫) : K_glob P 𝔫) = jK P 𝔫 cl (x : K_ext (ep_fn P 𝔫 cl)) := rfl

lemma ιO_glob_comp_jO (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (cl : NarrowClassGroup F) :
    (ιO_glob P 𝔫).comp (jO P 𝔫 cl) = ιO_ext (ep_fn P 𝔫 cl) :=
  RingHom.ext fun x ↦ ιK_glob_jK P 𝔫 cl x.1

/-- Galois restriction `Gal(K_glob P 𝔫 / ℚ) →* Gal(K_ext (ep_fn P 𝔫 cl) / ℚ)`. -/
def resGal (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (cl : NarrowClassGroup F) :
    Gal(K_glob P 𝔫/ℚ) →* Gal(K_ext (ep_fn P 𝔫 cl)/ℚ) :=
  letI : Algebra (K_ext (ep_fn P 𝔫 cl)) (K_glob P 𝔫) := (jK P 𝔫 cl).toRingHom.toAlgebra
  letI : IsScalarTower ℚ (K_ext (ep_fn P 𝔫 cl)) (K_glob P 𝔫) :=
    IsScalarTower.of_algebraMap_eq fun q ↦ ((jK P 𝔫 cl).commutes q).symm
  letI : IsCyclotomicExtension {m_ext (ep_fn P 𝔫 cl)} ℚ (K_ext (ep_fn P 𝔫 cl)) :=
    CyclotomicField.isCyclotomicExtension (m_ext (ep_fn P 𝔫 cl)) ℚ
  letI : IsGalois ℚ (K_ext (ep_fn P 𝔫 cl)) :=
    IsCyclotomicExtension.isGalois {m_ext (ep_fn P 𝔫 cl)} ℚ (K_ext (ep_fn P 𝔫 cl))
  AlgEquiv.restrictNormalHom (F := ℚ) (K_ext (ep_fn P 𝔫 cl))

lemma jK_resGal (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (cl : NarrowClassGroup F)
    (σ : Gal(K_glob P 𝔫/ℚ)) (x : K_ext (ep_fn P 𝔫 cl)) :
    jK P 𝔫 cl (resGal P 𝔫 cl σ x) = σ (jK P 𝔫 cl x) := by
  let : Algebra (K_ext (ep_fn P 𝔫 cl)) (K_glob P 𝔫) := (jK P 𝔫 cl).toRingHom.toAlgebra
  have : IsScalarTower ℚ (K_ext (ep_fn P 𝔫 cl)) (K_glob P 𝔫) :=
    IsScalarTower.of_algebraMap_eq fun q ↦ ((jK P 𝔫 cl).commutes q).symm
  let : IsCyclotomicExtension {m_ext (ep_fn P 𝔫 cl)} ℚ (K_ext (ep_fn P 𝔫 cl)) :=
    CyclotomicField.isCyclotomicExtension (m_ext (ep_fn P 𝔫 cl)) ℚ
  let : IsGalois ℚ (K_ext (ep_fn P 𝔫 cl)) :=
    IsCyclotomicExtension.isGalois {m_ext (ep_fn P 𝔫 cl)} ℚ (K_ext (ep_fn P 𝔫 cl))
  exact AlgEquiv.restrictNormal_commutes σ (K_ext (ep_fn P 𝔫 cl)) x

lemma jO_resGal (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (cl : NarrowClassGroup F)
    (σ : Gal(K_glob P 𝔫/ℚ)) (x : O_ext (ep_fn P 𝔫 cl)) :
    jO P 𝔫 cl (ringOfIntegersAlgEquiv (resGal P 𝔫 cl σ) x) =
      ringOfIntegersAlgEquiv σ (jO P 𝔫 cl x) :=
  Subtype.ext (jK_resGal P 𝔫 cl σ x.1)

end GlobalCyclotomic

section UniformWeightAndProduct

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Base line-bundle weight `W₀ = 2 · 2^g`. -/
def W0_val (F : Type) [Field F] [NumberField F] : ℕ := 2 * 2 ^ Module.finrank ℚ F

/-- Product of component indices `E_all := ∏ cl, extIndexInOne (ep_fn P 𝔫 cl)`. -/
def E_all (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) : ℕ :=
  letI : Fintype (NarrowClassGroup F) := Fintype.ofFinite (NarrowClassGroup F)
  ∏ cl : NarrowClassGroup F, extIndexInOne (ep_fn P 𝔫 cl)

lemma E_all_pos (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) : 0 < E_all P 𝔫 := by
  dsimp only [E_all]
  exact Finset.prod_pos fun cl _ ↦ extIndexInOne_pos (ep_fn P 𝔫 cl)

/-- Common global base weight `W_tot := E_all * W₀`. -/
def W_tot (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) : ℕ :=
  E_all P 𝔫 * W0_val F

lemma two_le_W_tot (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) : 2 ≤ W_tot P 𝔫 := by
  have hE := E_all_pos P 𝔫
  have hW : 2 ≤ W0_val F := by
    have hp : 1 ≤ 2 ^ Module.finrank ℚ F := Nat.one_le_pow _ _ (by norm_num)
    dsimp only [W0_val]; omega
  dsimp only [W_tot]; nlinarith

lemma even_W_tot (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) : Even (W_tot P 𝔫) :=
  ⟨E_all P 𝔫 * 2 ^ Module.finrank ℚ F, by dsimp only [W_tot, W0_val]; ring⟩

/-- Per-component tensor degree `d_cl cl = (E_all / extIndexInOne (ep_fn cl)) * d_glob`. -/
def d_cl (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ)
    (cl : NarrowClassGroup F) : ℕ :=
  (E_all P 𝔫 / extIndexInOne (ep_fn P 𝔫 cl)) * d_glob

lemma extIndexInOne_mul_d_cl (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ)
    (cl : NarrowClassGroup F) :
    extIndexInOne (ep_fn P 𝔫 cl) * d_cl P 𝔫 d_glob cl = E_all P 𝔫 * d_glob := by
  have hdvd : extIndexInOne (ep_fn P 𝔫 cl) ∣ E_all P 𝔫 := by
    let : Fintype (NarrowClassGroup F) := Fintype.ofFinite (NarrowClassGroup F)
    dsimp only [E_all]
    exact Finset.dvd_prod_of_mem (fun c ↦ extIndexInOne (ep_fn P 𝔫 c)) (Finset.mem_univ cl)
  rw [d_cl, ← mul_assoc, Nat.mul_div_cancel' hdvd]

lemma d_cl_pos (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) {d_glob : ℕ} (hd : 0 < d_glob)
    (cl : NarrowClassGroup F) : 0 < d_cl P 𝔫 d_glob cl := by
  have h1 : 0 < extIndexInOne (ep_fn P 𝔫 cl) * d_cl P 𝔫 d_glob cl := by
    rw [extIndexInOne_mul_d_cl]; exact mul_pos (E_all_pos P 𝔫) hd
  exact Nat.pos_of_mul_pos_left h1

/-- Exact rational norm factor `(N t_cl)^{-K / 2} ∈ ℚˣ` when `K` is even. -/
def normFactor_rat (P : PolarizationData F) (K_wt : ℤ) (cl : NarrowClassGroup F) : ℚ :=
  (FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) ^ (-(K_wt / 2))

omit [NumberField.IsTotallyReal F] in
lemma normFactor_rat_ne_zero (P : PolarizationData F) (K_wt : ℤ) (cl : NarrowClassGroup F) :
    normFactor_rat P K_wt cl ≠ 0 := by
  have hne : (FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) ≠ 0 :=
    FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero (P.t cl))
  exact zpow_ne_zero _ hne

omit [NumberField.IsTotallyReal F] in
lemma normFactor_rat_eq (P : PolarizationData F) {K_wt : ℤ} (hK : Even K_wt)
    (cl : NarrowClassGroup F) :
    (normFactor_rat P K_wt cl : ℂ) = normFactor P K_wt cl := by
  obtain ⟨m, rfl⟩ := hK
  have hdiv : -((m + m : ℤ) / 2) = -m := by omega
  have hdivR : -((m + m : ℤ) : ℝ) / 2 = ((-m : ℤ) : ℝ) := by push_cast; ring
  dsimp only [normFactor_rat, normFactor]
  rw [hdiv, Rat.cast_zpow, hdivR, Real.rpow_intCast, Complex.ofReal_zpow]
  simp

/-- Shift multiplier `m₀` ensuring `w_sh = m₀ * W_tot - k ≥ 4`. -/
def shift_mult (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (k : ℤ) : ℕ :=
  (k.toNat + 4) / W_tot P 𝔫 + 1

lemma shift_mult_pos (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (k : ℤ) :
    0 < shift_mult P 𝔫 k := Nat.succ_pos _

/-- Shifting Eisenstein weight `w_sh := shift_mult * W_tot - k`. -/
def w_sh_val (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (k : ℤ) : ℤ :=
  ((shift_mult P 𝔫 k * W_tot P 𝔫 : ℕ) : ℤ) - k

lemma four_le_w_sh_val (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) {k : ℤ} (hk : 2 ≤ k) :
    4 ≤ w_sh_val P 𝔫 k := by
  have hW : 0 < W_tot P 𝔫 := lt_of_lt_of_le (by norm_num) (two_le_W_tot P 𝔫)
  have hdiv := Nat.lt_div_mul_add hW (a := k.toNat + 4)
  have hW_mul : k.toNat + 4 < shift_mult P 𝔫 k * W_tot P 𝔫 := by
    dsimp only [shift_mult]; nlinarith
  have hkN : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (by omega)
  dsimp only [w_sh_val]; omega

lemma add_w_sh_val (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (k : ℤ) :
    k + w_sh_val P 𝔫 k = ((shift_mult P 𝔫 k * W_tot P 𝔫 : ℕ) : ℤ) := by
  dsimp only [w_sh_val]; ring

attribute [local instance] extOAlgebraℂ

lemma extractRatio_W0_ext_mul {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {cl : NarrowClassGroup F} (ep : ExtParams P 𝔫 cl) (d₁ d₂ : ℕ)
    (s₁ : Γ((TauCeti.tensorPow (L0Ext_O ep) d₁).obj, ⊤))
    (s₂ : Γ((TauCeti.tensorPow (L0Ext_O ep) d₂).obj, ⊤)) :
    extractRatio_W0_ext ep (d₁ + d₂)
        ((HodgeFrame.tensorPowAddIso (L0Ext_O ep) d₁ d₂).inv.hom.app ⊤
          (mulSections _ _ ⊤ s₁ s₂)) =
      extractRatio_W0_ext ep d₁ s₁ * extractRatio_W0_ext ep d₂ s₂ := by
  let s₁₂ := (HodgeFrame.tensorPowAddIso (L0Ext_O ep) d₁ d₂).inv.hom.app ⊤
    (mulSections _ _ ⊤ s₁ s₂)
  have hq := qOExt_mul ep d₁ d₂ s₁ s₂
  change qO_V0_ext ep (extractRatio_W0_ext ep (d₁ + d₂) s₁₂) * denomQ0_ext ep ^ (d₁ + d₂) =
    (qO_V0_ext ep (extractRatio_W0_ext ep d₁ s₁) * denomQ0_ext ep ^ d₁) *
      (qO_V0_ext ep (extractRatio_W0_ext ep d₂ s₂) * denomQ0_ext ep ^ d₂) at hq
  have hr : qO_V0_ext ep (extractRatio_W0_ext ep (d₁ + d₂) s₁₂) * denomQ0_ext ep ^ (d₁ + d₂) =
      qO_V0_ext ep (extractRatio_W0_ext ep d₁ s₁ * extractRatio_W0_ext ep d₂ s₂) *
        denomQ0_ext ep ^ (d₁ + d₂) := by
    rw [hq, map_mul, pow_add]; ring
  exact qO_V0_ext_injective ep (mul_right_cancel₀ (pow_ne_zero _ (denomQ0_ext_ne_zero ep)) hr)

/-- Complex analytification of `extBaseSectionC` is multiplicative under `tensorPowAddIso`. -/
theorem anFun_ℂ_baseSectionC_mul {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {cl : NarrowClassGroup F} (ep : ExtParams P 𝔫 cl) {D₁ D₂ : ℕ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (s₁ : Γ((TauCeti.tensorPow (L0Ext_O ep) D₁).obj, ⊤))
    (s₂ : Γ((TauCeti.tensorPow (L0Ext_O ep) D₂).obj, ⊤)) :
    anFun_ℂ ep (add_pos hD₁ hD₂) (extBaseSectionC ep (D₁ + D₂)
        ((HodgeFrame.tensorPowAddIso (L0Ext_O ep) D₁ D₂).inv.hom.app ⊤
          (mulSections _ _ ⊤ s₁ s₂))) =
      anFun_ℂ ep hD₁ (extBaseSectionC ep D₁ s₁) *
        anFun_ℂ ep hD₂ (extBaseSectionC ep D₂ s₂) := by
  let _ : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
  let j₀ : ExtNonemptyIdx ep := ⟨Sum.inl (Sum.inl 0), W_ℂ_zero_nonempty ep⟩
  obtain ⟨z₀, hz₀⟩ := V_chart_zero_nonempty ep
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp ((isOpen_V_chart ep j₀.1).mem_nhds hz₀)
  let s₁₂ := (HodgeFrame.tensorPowAddIso (L0Ext_O ep) D₁ D₂).inv.hom.app ⊤
    (mulSections _ _ ⊤ s₁ s₂)
  let diff : HolomorphicHalfSpaceRing F :=
    anFun_ℂ ep (add_pos hD₁ hD₂) (extBaseSectionC ep (D₁ + D₂) s₁₂) -
      anFun_ℂ ep hD₁ (extBaseSectionC ep D₁ s₁) * anFun_ℂ ep hD₂ (extBaseSectionC ep D₂ s₂)
  suffices h0 : diff = 0 from sub_eq_zero.mp h0
  by_contra hne
  obtain ⟨z, hz_ball, hz_ne⟩ := halfSpaceSet_restrict_ne_zero hne hr fun u hu ↦ (hr_sub hu).1
  apply hz_ne; dsimp only [diff]
  change (anFun_ℂ ep (add_pos hD₁ hD₂) (extBaseSectionC ep (D₁ + D₂) s₁₂)).1 _ -
    (anFun_ℂ ep hD₁ (extBaseSectionC ep D₁ s₁)).1 _ *
      (anFun_ℂ ep hD₂ (extBaseSectionC ep D₂ s₂)).1 _ = 0
  have hzv := (hr_sub hz_ball)
  rw [anFun_ℂ_eq_chart ep (add_pos hD₁ hD₂) _ j₀ hzv,
    anFun_ℂ_eq_chart ep hD₁ _ j₀ hzv, anFun_ℂ_eq_chart ep hD₂ _ j₀ hzv]
  dsimp only [extBaseSectionC]
  rw [extractRatio_ℂ_baseChange_tmul ep (add_pos hD₁ hD₂) s₁₂,
    extractRatio_ℂ_baseChange_tmul ep hD₁ s₁, extractRatio_ℂ_baseChange_tmul ep hD₂ s₂,
    extractRatio_W0_ext_mul ep D₁ D₂ s₁ s₂, map_mul, map_mul, HolomorphicOnOpen.eval_mul, pow_add]
  ring

end UniformWeightAndProduct

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
