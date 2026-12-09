module

public import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut.GalTensorAction
public import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut.GeneralABruhatMod
public import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut.GeneralAFourier
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.GlobalSubspaceBase
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.QSeriesBridge
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NthRewrite
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar

/-!
# Shared Convergence & Case Helpers for General-`A` Bruhat Reciprocity (`GeneralABruhatCore`)

Provides `even_d_glob_W_tot`, `isConvergentQSeries_slash_borel`, `slash_upper_gal_qExp` (`c = 0`),
and `slash_bruhat_gal_qExp` (`c ≠ 0`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Complex IsDedekindDomain Module NumberField Submodule TauCeti
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.Rationality
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Classical Matrix nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut

section Helpers

variable {F : Type} [Field F]

lemma conjDiagCσ_mem_GL2Plus [NumberField F] (c_σ : ℕ) (hc : c_σ ≠ 0) {A : GL (Fin 2) F}
    (hA : A ∈ GL2Plus F) : conjDiagCσ c_σ hc A ∈ GL2Plus F := by
  rw [mem_GL2Plus_iff, conjDiagCσ_det]; exact mem_GL2Plus_iff.mp hA

lemma isTotallyPositive_sq_div {a δ : F} (ha : a ≠ 0) (hδ : NumberField.IsTotallyPositive δ) :
    NumberField.IsTotallyPositive (a ^ 2 / δ) :=
  NumberField.isTotallyPositive_iff.mpr fun w hw ↦ by
    rw [map_div₀, map_pow]
    exact div_pos (sq_pos_of_ne_zero ((map_ne_zero _).mpr ha))
      (NumberField.isTotallyPositive_iff.mp hδ w hw)

lemma span_mul_unit [NumberField F] {u : F} (hu0 : u ≠ 0) (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    (FractionalIdeal.spanSingleton (𝓞 F)⁰ u * (M : FractionalIdeal (𝓞 F)⁰ F) :
      FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
  mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hu0) (Units.ne_zero M)

lemma sup_frac_ne_zero (M₁ M₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    (M₁ : FractionalIdeal (𝓞 F)⁰ F) ⊔ (M₂ : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
  fun h ↦ Units.ne_zero M₁ (le_antisymm (le_sup_left.trans h.le) bot_le)

end Helpers

section GeneralABruhatCore

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
lemma even_W0_mul (m : ℕ) : Even (((m * W0_val F : ℕ) : ℤ)) :=
  ⟨((m * 2 ^ Module.finrank ℚ F : ℕ) : ℤ), by
    dsimp only [W0_val]; push_cast; ring⟩

lemma even_d_glob_W_tot (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ) :
    Even (((d_glob * W_tot P 𝔫 : ℕ) : ℤ)) := by
  let cl : NarrowClassGroup F := 1
  rw [show (d_glob * W_tot P 𝔫 : ℕ) = D_cl P 𝔫 d_glob cl * W0_val F from
    (D_cl_mul_W0 P 𝔫 d_glob cl).symm]
  exact even_W0_mul (D_cl P 𝔫 d_glob cl)

lemma isConvergentQSeries_constMul {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (c : ℂ)
    {S : FormalQSeries F M ℂ} {G : HilbertHalfSpace F → ℂ} (hS : IsConvergentQSeries S G) :
    IsConvergentQSeries (FormalQSeries.constHom c * S) (fun z ↦ c * G z) := by
  have h := hasSum_formalQSeries_mul (isConvergentQSeries_constHom (M := M) c) hS
  intro z; simpa using h z

lemma isConvergentQSeries_slash_borel {K : ℤ} (hK : Even K)
    {a δ : F} (ha : a ≠ 0) (hδ : NumberField.IsTotallyPositive δ) (t : F)
    (M uM : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (huM : (uM : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (a ^ 2 / δ) * (M : FractionalIdeal (𝓞 F)⁰ F))
    {S : FormalQSeries F M ℂ} {ψ : HilbertHalfSpace F → ℂ} (hS : IsConvergentQSeries S ψ) :
    let hda : δ / a ≠ 0 := div_ne_zero (isTotallyPositive_ne_zero hδ) ha
    let B := E12 t * diagGLF (Units.mk0 a ha) (Units.mk0 (δ / a) hda)
    IsConvergentQSeries
      (FormalQSeries.constHom (borelDiagFactor_rat K a (δ / a) : ℂ) *
        scaleQ (a ^ 2 / δ) (isTotallyPositive_sq_div ha hδ) M uM huM (twistQ t S))
      (slash K B ψ) := by
  intro hda B
  have hconv := isConvergentQSeries_scaleQ_twistQ ha hδ t M uM huM hS
  have hsl : slash K B ψ = fun z ↦ (borelDiagFactor_rat K a (δ / a) : ℂ) * ψ (B • z) :=
    funext fun z ↦ by
      change automorphyFactor K B z * ψ (B • z) = _
      rw [automorphyFactor_E12_mul_diagGLF hK ha hda t z]
  rw [hsl]
  exact isConvergentQSeries_constMul _ hconv

lemma slash_homog_combo_eq' {n : ℕ} {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {cl : NarrowClassGroup F} (ep : ExtParams P 𝔫 cl) {D degD : ℕ} {W : ℤ}
    (hW : W + ((degD * W0_val F : ℕ) : ℤ) = (((degD + D) * W0_val F : ℕ) : ℤ))
    (φ : HilbertHalfSpace F → ℂ) (b : Fin n → ℂ)
    (Den : MvPolynomial (ExtIndex ep) (CommRingCat.of (O_ext ep)))
    (Num : Fin n → MvPolynomial (ExtIndex ep) (CommRingCat.of (O_ext ep)))
    (heq : ∀ z, φ z * (evHol_O ep Den).1 z = ∑ i : Fin n, b i * (evHol_O ep (Num i)).1 z)
    (d : F) (z : HilbertHalfSpace F) :
    slash W (E21 d) φ z * slash ((degD * W0_val F : ℕ) : ℤ) (E21 d) (evHol_O ep Den).1 z =
      ∑ i : Fin n, b i * slash (((degD + D) * W0_val F : ℕ) : ℤ) (E21 d) (evHol_O ep (Num i)).1 z := by
  have hsl := congrFun (slash_add_weight W ((degD * W0_val F : ℕ) : ℤ) (E21 d)
    φ (fun z' ↦ (evHol_O ep Den).1 z')) z
  rw [hW, show (fun z' ↦ φ z' * (evHol_O ep Den).1 z') =
      fun z' ↦ ∑ i : Fin n, b i * (evHol_O ep (Num i)).1 z' from funext heq] at hsl
  dsimp only [slash] at hsl ⊢
  rw [← hsl, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

lemma formalQSeriesEmbed_map' {M₁ M₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hle : (M₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ (M₂ : FractionalIdeal (𝓞 F)⁰ F))
    {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (f : FormalQSeries F M₁ R) :
    TateCuspData.mapFormalQSeries φ (formalQSeriesEmbed hle R f) =
      formalQSeriesEmbed hle S (TateCuspData.mapFormalQSeries φ f) := by
  ext ν; change φ (if h : _ then f.coeff _ else 0) = if h : _ then φ (f.coeff _) else 0
  split_ifs <;> simp

lemma isConvergentQSeries_zero_eq {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {S : FormalQSeries F M ℂ} {ψ : HilbertHalfSpace F → ℂ}
    (hS : IsConvergentQSeries S ψ) (h0 : S = 0) : ψ = 0 := by
  ext z
  have hsum := (hS z).2
  rw [h0] at hsum
  have hzero : (fun ν : PosSupport M ↦ (0 : FormalQSeries F M ℂ).coeff ν * eF (↑ν) z) = 0 := by
    ext ν; change (0 : ℂ) * eF (↑ν) z = 0; simp
  rw [hzero] at hsum
  exact hsum.unique hasSum_zero

lemma component_eq_compAnRight (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F)
    (𝔫 : (Ideal (𝓞 F))⁰) {d_glob : ℕ} (hd : 0 < d_glob) (cl : NarrowClassGroup F)
    {f : AdelicFn F} (hf : f ∈ ModularForms ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) (K1 𝔫)) :
    letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
    let z := (anFullEquiv hF P 𝔫 hd).symm
      fun c' ↦ ⟨component P c' f, component_mem_pkg hF P 𝔫 hd hf c'⟩
    component P cl f = (compAnRight hF P 𝔫 hd cl
      (compCancelLeft P 𝔫 d_glob cl (projCompExt P 𝔫 d_glob cl z))).1 := by
  let : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
  intro z
  have h1 : (anCompEquiv hF P 𝔫 hd cl (projCompExt P 𝔫 d_glob cl z)).1 =
      (compAnRight hF P 𝔫 hd cl (compCancelLeft P 𝔫 d_glob cl (projCompExt P 𝔫 d_glob cl z))).1 := rfl
  have h2 := anFullEquiv_eq_anCompEquiv_projExt hF P 𝔫 hd cl z
  have h3 : (anFullEquiv hF P 𝔫 hd z cl).1 = component P cl f :=
    congrArg Subtype.val (congrFun ((anFullEquiv hF P 𝔫 hd).apply_symm_apply
      (fun c' ↦ ⟨component P c' f, component_mem_pkg hF P 𝔫 hd hf c'⟩)) cl)
  exact h3.symm.trans (h2.trans h1)

lemma e21Mod_int_scale {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}
    (ep : ExtParams P 𝔫 cl) {M_W D : ℕ} {c : F} (z : ℤ)
    (hc1 : ∀ n ∈ ({1, 4} : Finset ℕ),
      (M_W : F) ^ 2 * c * (2 * (n : F) * ep.e)⁻¹ * 1 ∈
        (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹)
    (hcross : ∀ b' ∈ extAllBFam ep, ∀ n ∈ ({1, 4} : Finset ℕ), ∀ r₀ : dualOneZ F,
      ((r₀ : F) - (n : F) * ep.e * b') * (M_W : F) * c * ((n : F) * ep.e)⁻¹ ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) *
          (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹)
    (hD_quad : ∀ b' ∈ extAllBFam ep, ∀ n ∈ ({1, 4} : Finset ℕ), ∀ r₀ : dualOneZ F,
      ((D / 2 : ℕ) : F) * (((r₀ : F) - (n : F) * ep.e * b') ^ 2 / ((n : F) * ep.e) * c) ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
    (∀ n ∈ ({1, 4} : Finset ℕ),
      (M_W : F) ^ 2 * ((z : F) * c) * (2 * (n : F) * ep.e)⁻¹ * 1 ∈
        (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹) ∧
    (∀ b' ∈ extAllBFam ep, ∀ n ∈ ({1, 4} : Finset ℕ), ∀ r₀ : dualOneZ F,
      ((r₀ : F) - (n : F) * ep.e * b') * (M_W : F) * ((z : F) * c) * ((n : F) * ep.e)⁻¹ ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) *
          (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹) ∧
    (∀ b' ∈ extAllBFam ep, ∀ n ∈ ({1, 4} : Finset ℕ), ∀ r₀ : dualOneZ F,
      ((D / 2 : ℕ) : F) * (((r₀ : F) - (n : F) * ep.e * b') ^ 2 /
        ((n : F) * ep.e) * ((z : F) * c)) ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) := by
  refine ⟨fun n hn ↦ ?_, fun b' hb' n hn r₀ ↦ ?_, fun b' hb' n hn r₀ ↦ ?_⟩
  · rw [show (M_W : F) ^ 2 * ((z : F) * c) * (2 * (n : F) * ep.e)⁻¹ * 1 =
        (z : 𝓞 F) • ((M_W : F) ^ 2 * c * (2 * (n : F) * ep.e)⁻¹ * 1) by
      rw [Algebra.smul_def, map_intCast]; ring]
    exact Submodule.smul_mem _ _ (hc1 n hn)
  · rw [show ((r₀ : F) - (n : F) * ep.e * b') * (M_W : F) * ((z : F) * c) * ((n : F) * ep.e)⁻¹ =
        (z : 𝓞 F) • (((r₀ : F) - (n : F) * ep.e * b') * (M_W : F) * c * ((n : F) * ep.e)⁻¹) by
      rw [Algebra.smul_def, map_intCast]; ring]
    exact Submodule.smul_mem _ _ (hcross b' hb' n hn r₀)
  · rw [show ((D / 2 : ℕ) : F) * (((r₀ : F) - (n : F) * ep.e * b') ^ 2 /
          ((n : F) * ep.e) * ((z : F) * c)) =
        (z : 𝓞 F) • (((D / 2 : ℕ) : F) * (((r₀ : F) - (n : F) * ep.e * b') ^ 2 /
          ((n : F) * ep.e) * c)) by
      rw [Algebra.smul_def, map_intCast]; ring]
    exact Submodule.smul_mem _ _ (hD_quad b' hb' n hn r₀)

lemma sum_classicalSubgroupForms_apply' {Γ : Subgroup (GL (Fin 2) F)} {W : ℤ} {n : ℕ}
    (f : Fin n → ClassicalSubgroupForms Γ W) (z : HilbertHalfSpace F) :
    (∑ i : Fin n, f i).1 z = ∑ i : Fin n, (f i).1 z := by
  induction (Finset.univ : Finset (Fin n)) using Finset.induction with
  | empty => simp
  | @insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact congrArg (_ + ·) ih

lemma σPoly_isHomogeneous' {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}
    (ep : ExtParams P 𝔫 cl) (σ_ext : Gal(K_ext ep / ℚ)) {d : ℕ}
    (M : MvPolynomial (ExtIndex ep) (CommRingCat.of (O_ext ep)))
    (hM : MvPolynomial.IsHomogeneous M d) :
    MvPolynomial.IsHomogeneous (σPoly ep σ_ext M) d := by
  nth_rw 1 [M.as_sum]; rw [map_sum (σPoly ep σ_ext)]
  exact Submodule.sum_mem (MvPolynomial.homogeneousSubmodule (ExtIndex ep) (O_ext ep) d) fun s hs ↦ by
    have hdeg : (s.sum fun _ k ↦ k) = d := by
      simpa [Finsupp.weight_apply] using hM (MvPolynomial.mem_support_iff.mp hs)
    have hmon : MvPolynomial.monomial s (M.coeff s) =
        MvPolynomial.C (M.coeff s) * ∏ j ∈ s.support, MvPolynomial.X j ^ s j := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod]
    rw [hmon, map_mul, map_prod]
    have hc : MvPolynomial.IsHomogeneous (σPoly ep σ_ext (MvPolynomial.C (M.coeff s))) 0 := by
      rw [σPoly, MvPolynomial.eval₂Hom_C]; exact MvPolynomial.isHomogeneous_C _ _
    have hp : ∀ s₀ : Finset (ExtIndex ep),
        MvPolynomial.IsHomogeneous (∏ j ∈ s₀, σPoly ep σ_ext (MvPolynomial.X j ^ s j))
          (∑ j ∈ s₀, s j) := by
      intro s₀; induction s₀ using Finset.induction with
      | empty => simp [MvPolynomial.isHomogeneous_one]
      | @insert a t hat ih =>
        rw [Finset.prod_insert hat, Finset.sum_insert hat, map_pow]
        have ha1 : MvPolynomial.IsHomogeneous (σPoly ep σ_ext (MvPolynomial.X a)) 1 := by
          rw [σPoly, MvPolynomial.eval₂Hom_X']
          simpa [zero_add] using (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X _ _)
        simpa [one_mul] using (ha1.pow (s a)).mul ih
    have hprod := hp s.support
    rw [show (∑ j ∈ s.support, s j) = d from hdeg] at hprod
    simpa [zero_add] using hc.mul hprod

/-- Upper-triangular (`c = 0`) branch of `slash_generalA_gal_qExp`. -/
theorem slash_upper_gal_qExp (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F)
    (𝔫 : (Ideal (𝓞 F))⁰) {d_glob : ℕ} (hd : 0 < d_glob) (cl : NarrowClassGroup F)
    {τ : ℂ ≃+* ℂ} {σ_gal : Gal(K_glob P 𝔫 / ℚ)}
    (hcompat : τ.toRingHom.comp (ιK_glob P 𝔫) = (ιK_glob P 𝔫).comp σ_gal.toRingHom)
    {f f_τ : AdelicFn F}
    (hf : f ∈ ModularForms ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) (K1 𝔫))
    (hf_τ : f_τ ∈ ModularForms ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) (K1 𝔫))
    (hq : qExp P ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) f_τ =
      QExpansion.map τ.toRingHom (qExp P ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) f))
    {A₀ : GL (Fin 2) F} (hA₀ : A₀ ∈ GL2Plus F)
    (ha : (A₀ : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0)
    (hc : (A₀ : Matrix (Fin 2) (Fin 2) F) 1 0 = 0)
    {D M_t c_σ : ℕ} (hD : 0 < D) (hMt : 0 < M_t) (hMt_D : M_t ∣ D) (hc_pos : 0 < c_σ)
    (hζσ : τ (Complex.exp (2 * Real.pi * Complex.I / (D : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I / (D : ℂ)) ^ c_σ)
    (ht_mem : (M_t : F) * ((A₀ : Matrix (Fin 2) (Fin 2) F) 0 0 *
      (A₀ : Matrix (Fin 2) (Fin 2) F) 0 1 / (A₀.det : F)) ∈
      FractionalIdeal.dual ℤ ℚ (P.t cl : FractionalIdeal (𝓞 F)⁰ F))
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {U : Subgroup (𝓞 F)ˣ} (hU : U.index ≠ 0)
    (hper1 : IsPeriodic I (slash ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) A₀ (component P cl f)))
    (hper2 : IsPeriodic I (slash ((d_glob * W_tot P 𝔫 : ℕ) : ℤ)
      (conjDiagCσ c_σ hc_pos.ne' A₀) (component P cl f_τ)))
    (hunit1 : ∀ u ∈ U, ∀ z,
      slash ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) A₀ (component P cl f)
        (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom (u ^ 2)) 1 • z) =
        slash ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) A₀ (component P cl f) z)
    (hunit2 : ∀ u ∈ U, ∀ z,
      slash ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) (conjDiagCσ c_σ hc_pos.ne' A₀) (component P cl f_τ)
        (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom (u ^ 2)) 1 • z) =
        slash ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) (conjDiagCσ c_σ hc_pos.ne' A₀) (component P cl f_τ) z) :
    TateCuspData.mapFormalQSeries τ.toRingHom
      (⟨fun ν ↦ fourierCoeff I (slash ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) A₀ (component P cl f)) ν.1⟩ :
        FormalQSeries F (dualFracUnit I) ℂ) =
      ⟨fun ν ↦ fourierCoeff I (slash ((d_glob * W_tot P 𝔫 : ℕ) : ℤ)
        (conjDiagCσ c_σ hc_pos.ne' A₀) (component P cl f_τ)) ν.1⟩ := by
  let ep := ep_fn P 𝔫 cl
  let Dcl := D_cl P 𝔫 d_glob cl
  let W : ℤ := ((d_glob * W_tot P 𝔫 : ℕ) : ℤ)
  have hW_even : Even W := even_d_glob_W_tot P 𝔫 d_glob
  let σ_ext := resGal P 𝔫 cl σ_gal
  let : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
  let : Algebra (O_ext ep) ℂ := (ιO_ext ep).toAlgebra
  let z := (anFullEquiv hF P 𝔫 hd).symm fun c' ↦ ⟨component P c' f, component_mem_pkg hF P 𝔫 hd hf c'⟩
  let z_τ := (anFullEquiv hF P 𝔫 hd).symm fun c' ↦ ⟨component P c' f_τ, component_mem_pkg hF P 𝔫 hd hf_τ c'⟩
  let w := compCancelLeft P 𝔫 d_glob cl (projCompExt P 𝔫 d_glob cl z)
  let w' := compCancelLeft P 𝔫 d_glob cl (projCompExt P 𝔫 d_glob cl z_τ)
  have hw_gal : w' = galCancelLeft ep Dcl τ σ_ext (σ_ℂ_ιO_ext hcompat) w :=
    modSubspace_galRingEquiv_of_qExp hF P 𝔫 hd hcompat hf hf_τ hq cl
  have hφ_eq := component_eq_compAnRight hF P 𝔫 hd cl hf
  have hφ'_eq := component_eq_compAnRight hF P 𝔫 hd cl hf_τ
  let a := (A₀ : Matrix (Fin 2) (Fin 2) F) 0 0
  let b := (A₀ : Matrix (Fin 2) (Fin 2) F) 0 1
  let δ := (A₀.det : F)
  let t := a * b / δ
  have hδ : NumberField.IsTotallyPositive δ := mem_GL2Plus_iff.mp hA₀
  have hda : δ / a ≠ 0 := div_ne_zero (isTotallyPositive_ne_zero hδ) ha
  let Dmat := diagGLF (Units.mk0 a ha) (Units.mk0 (δ / a) hda)
  let B := E12 t * Dmat
  let B_σ := E12 ((c_σ : F) * t) * Dmat
  have hA1_eq : A₀ = B := upper_rightDiag_eq A₀ ha hc
  have hAσ_eq : conjDiagCσ c_σ hc_pos.ne' A₀ = B_σ := by
    rw [hA1_eq, conjDiagCσ_mul, conjDiagCσ_E12, conjDiagCσ_diagGLF]
  have hγ_inv : ∀ γ ∈ Gamma P 𝔫 cl, slash W γ (component P cl f) = component P cl f :=
    fun γ hγ ↦ component_slash_eq P hf hγ
  have hγ_inv' : ∀ γ ∈ Gamma P 𝔫 cl, slash W γ (component P cl f_τ) = component P cl f_τ :=
    fun γ hγ ↦ component_slash_eq P hf_τ hγ
  obtain ⟨hF_conv, hq_F⟩ := q_compCancel_eq_embed_fourier hF P 𝔫 hd cl w (hφ_eq ▸ hγ_inv)
  obtain ⟨hF'_conv, hq_F'⟩ := q_compCancel_eq_embed_fourier hF P 𝔫 hd cl w' (hφ'_eq ▸ hγ_inv')
  rw [← hφ_eq] at hF_conv hq_F; rw [← hφ'_eq] at hF'_conv hq_F'
  let F_φ : FormalQSeries F (P.t cl) ℂ := ⟨fun ν ↦ fourierCoeff (periodIdeal P cl) (component P cl f) ν.1⟩
  let F_φ' : FormalQSeries F (P.t cl) ℂ := ⟨fun ν ↦ fourierCoeff (periodIdeal P cl) (component P cl f_τ) ν.1⟩
  have hmap_Fφ : TateCuspData.mapFormalQSeries τ.toRingHom F_φ = F_φ' := by
    apply formalQSeriesEmbed_injective (polarization_le_rmExtQLattice ep) ℂ
    rw [← formalQSeriesEmbed_map', ← hq_F, ← hq_F', hw_gal,
      ← q_compCancel_galCancelLeft ep Dcl τ σ_ext (σ_ℂ_ιO_ext hcompat) w]
  let u := a ^ 2 / δ
  have hu : NumberField.IsTotallyPositive u := isTotallyPositive_sq_div ha hδ
  let uM : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
    Units.mk0 (FractionalIdeal.spanSingleton (𝓞 F)⁰ u * (P.t cl : FractionalIdeal (𝓞 F)⁰ F))
      (span_mul_unit (isTotallyPositive_ne_zero hu) (P.t cl))
  let huM : (uM : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ u * (P.t cl : FractionalIdeal (𝓞 F)⁰ F) := rfl
  let ratC : ℂ := (borelDiagFactor_rat W a (δ / a) : ℂ)
  let S₁ : FormalQSeries F uM ℂ := FormalQSeries.constHom ratC * scaleQ u hu (P.t cl) uM huM (twistQ t F_φ)
  let S₂ : FormalQSeries F uM ℂ :=
    FormalQSeries.constHom ratC * scaleQ u hu (P.t cl) uM huM (twistQ ((c_σ : F) * t) F_φ')
  have hS1_conv : IsConvergentQSeries S₁ (slash W A₀ (component P cl f)) := by
    rw [hA1_eq]; exact isConvergentQSeries_slash_borel hW_even ha hδ t (P.t cl) uM huM hF_conv
  have hS2_conv : IsConvergentQSeries S₂ (slash W (conjDiagCσ c_σ hc_pos.ne' A₀) (component P cl f_τ)) := by
    rw [hAσ_eq]; exact isConvergentQSeries_slash_borel hW_even ha hδ ((c_σ : F) * t) (P.t cl) uM huM hF'_conv
  have hmap_S : TateCuspData.mapFormalQSeries τ.toRingHom S₁ = S₂ := by
    dsimp only [S₁, S₂]
    have hτ_rat : τ.toRingHom ratC = ratC := by simp [ratC]
    rw [map_mul, mapFormalQSeries_constHom, hτ_rat,
      scaleQ_map, twistQ_map_of_mem hMt hMt_D hD hζσ ht_mem, hmap_Fφ]
  let F₁ : FormalQSeries F (dualFracUnit I) ℂ := ⟨fun ν ↦ fourierCoeff I (slash W A₀ (component P cl f)) ν.1⟩
  let F₂ : FormalQSeries F (dualFracUnit I) ℂ :=
    ⟨fun ν ↦ fourierCoeff I (slash W (conjDiagCσ c_σ hc_pos.ne' A₀) (component P cl f_τ)) ν.1⟩
  have hF1_conv : IsConvergentQSeries F₁ (slash W A₀ (component P cl f)) :=
    isConvergentQSeries_of_unitInv hF hU ((hf.1.2 (componentRep P cl)).slash W hA₀) hper1 hunit1
  have hF2_conv : IsConvergentQSeries F₂
      (slash W (conjDiagCσ c_σ hc_pos.ne' A₀) (component P cl f_τ)) :=
    isConvergentQSeries_of_unitInv hF hU
      ((hf_τ.1.2 (componentRep P cl)).slash W (conjDiagCσ_mem_GL2Plus c_σ hc_pos.ne' hA₀)) hper2 hunit2
  let L_sup : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
    Units.mk0 ((uM : FractionalIdeal (𝓞 F)⁰ F) ⊔ (dualFracUnit I : FractionalIdeal (𝓞 F)⁰ F))
      (sup_frac_ne_zero uM (dualFracUnit I))
  have hL_le : (uM : FractionalIdeal (𝓞 F)⁰ F) ≤ (L_sup : FractionalIdeal (𝓞 F)⁰ F) := le_sup_left
  have hR_le : (dualFracUnit I : FractionalIdeal (𝓞 F)⁰ F) ≤ (L_sup : FractionalIdeal (𝓞 F)⁰ F) := le_sup_right
  have hS1_eq := formalQSeries_eq_of_isConvergentQSeries_eq
    (isConvergentQSeries_embed hL_le hS1_conv) (isConvergentQSeries_embed hR_le hF1_conv)
  have hS2_eq := formalQSeries_eq_of_isConvergentQSeries_eq
    (isConvergentQSeries_embed hL_le hS2_conv) (isConvergentQSeries_embed hR_le hF2_conv)
  exact formalQSeriesEmbed_injective hR_le ℂ <| by
    change formalQSeriesEmbed hR_le ℂ (TateCuspData.mapFormalQSeries τ.toRingHom F₁) =
      formalQSeriesEmbed hR_le ℂ F₂
    rw [← formalQSeriesEmbed_map', ← hS1_eq, formalQSeriesEmbed_map', hmap_S, hS2_eq]

end GeneralABruhatCore

end Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut
