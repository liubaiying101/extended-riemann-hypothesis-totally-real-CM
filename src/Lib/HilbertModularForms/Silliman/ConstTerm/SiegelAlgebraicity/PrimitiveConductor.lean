module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

/-!
# Primitive Element, Discriminant, and Conductor for Finite Extensions of `ℂ[X₁, ..., X_g]`

For an integral domain `B` with an injective, module-finite `ℂ`-algebra map
`ι : MvPolynomial (Fin g) ℂ →ₐ[ℂ] B`, constructs:
- `y : B` primitive for `Frac(B) / Frac(ℂ[X₁, ..., X_g])` with monic minimal polynomial
  `μ : (MvPolynomial (Fin g) ℂ)[X]` of degree `d ≥ 1`,
- `D_disc ≠ 0` with `U * μ + V * derivative μ = C D_disc`,
- `c_cond ≠ 0` with `∀ b : B, ι c_cond * b ∈ Algebra.adjoin R {y}`,
- `pointOverRoot`: for any `t : Fin g → ℂ` with `c_cond(t) ≠ 0` and any root `λ` of `μ_t`,
  constructs the unique `p : B →ₐ[ℂ] ℂ` lying over `t` with `p y = λ`.
-/

@[expose] public section

noncomputable section

open Complex Module Polynomial
open scoped Classical nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity

section PrimitiveConductor

variable {g : ℕ} {B : Type*} [CommRing B] [Algebra ℂ B]

/-- Bundled primitive element, monic minimal polynomial, discriminant Bezout relation, and conductor
for a module-finite domain extension `ι : MvPolynomial (Fin g) ℂ →ₐ[ℂ] B`. -/
structure PrimitiveConductorData (ι : MvPolynomial (Fin g) ℂ →ₐ[ℂ] B) where
  y : B
  μ : Polynomial (MvPolynomial (Fin g) ℂ)
  hμ_monic : μ.Monic
  hd_pos : 1 ≤ μ.natDegree
  hμ_eval : Polynomial.eval₂ ι.toRingHom y μ = 0
  hμ_min : ∀ Q : Polynomial (MvPolynomial (Fin g) ℂ),
    Polynomial.eval₂ ι.toRingHom y Q = 0 → μ ∣ Q
  U : Polynomial (MvPolynomial (Fin g) ℂ)
  V : Polynomial (MvPolynomial (Fin g) ℂ)
  D_disc : MvPolynomial (Fin g) ℂ
  hD_disc_ne : D_disc ≠ 0
  hbezout : U * μ + V * Polynomial.derivative μ = Polynomial.C D_disc
  c_cond : MvPolynomial (Fin g) ℂ
  hc_cond_ne : c_cond ≠ 0
  hcond : ∀ b : B, ∃ P : Polynomial (MvPolynomial (Fin g) ℂ),
    ι c_cond * b = Polynomial.eval₂ ι.toRingHom y P

private lemma exists_primitiveConductor_core {R B : Type*}
    [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [CharZero (FractionRing R)]
    [CommRing B] [IsDomain B] [Algebra R B] [FaithfulSMul R B] [Module.Finite R B] :
    ∃ (y : B) (μ : Polynomial R) (U V : Polynomial R) (D_disc c_cond : R),
      μ.Monic ∧ 1 ≤ μ.natDegree ∧
      Polynomial.eval₂ (algebraMap R B) y μ = 0 ∧
      (∀ Q : Polynomial R, Polynomial.eval₂ (algebraMap R B) y Q = 0 → μ ∣ Q) ∧
      D_disc ≠ 0 ∧ U * μ + V * Polynomial.derivative μ = Polynomial.C D_disc ∧
      c_cond ≠ 0 ∧ ∀ b : B, ∃ P : Polynomial R,
        algebraMap R B c_cond * b = Polynomial.eval₂ (algebraMap R B) y P := by
  have hint : Algebra.IsIntegral R B := Algebra.IsIntegral.of_finite R B
  let K_R := FractionRing R
  let L_B := FractionRing B
  have hK_map : Function.Injective ((algebraMap B L_B).comp (algebraMap R B)) :=
    (IsFractionRing.injective B L_B).comp (FaithfulSMul.algebraMap_injective R B)
  let fKL : K_R →+* L_B := IsFractionRing.lift hK_map
  let _ : Algebra K_R L_B := fKL.toAlgebra
  have hfl (r : R) : fKL (algebraMap R K_R r) = algebraMap B L_B (algebraMap R B r) :=
    IsFractionRing.lift_algebraMap hK_map r
  have htower_RL : IsScalarTower R K_R L_B :=
    { smul_assoc := fun r x z ↦ by
        simp only [Algebra.smul_def, map_mul, mul_assoc]; congr 1; exact hfl r }
  have hR_to_L (r : R) : algebraMap R L_B r = algebraMap B L_B (algebraMap R B r) := rfl
  have hdiv_R (b : B) (hb : b ≠ 0) : ∃ (c : B) (r : R), r ≠ 0 ∧ b * c = algebraMap R B r := by
    have hp := hint.isIntegral b
    let q := minpoly R b
    have hq_ne : q ≠ 0 := minpoly.ne_zero hp
    have hq0 : q.coeff 0 ≠ 0 := by
      intro h0
      obtain ⟨q', hq'⟩ := Polynomial.X_dvd_iff.mpr h0
      have hroot : Polynomial.aeval b (Polynomial.X * q') = 0 := hq' ▸ minpoly.aeval R b
      rw [map_mul, Polynomial.aeval_X] at hroot
      have hq'0 : Polynomial.aeval b q' = 0 := (mul_eq_zero.mp hroot).resolve_left hb
      have hq'_ne : q' ≠ 0 := fun h ↦ hq_ne (by rw [hq', h, mul_zero])
      have hdeg_lt : q'.natDegree < q.natDegree := by rw [hq', Polynomial.natDegree_X_mul hq'_ne]; omega
      exact not_le.mpr hdeg_lt (Polynomial.natDegree_le_of_dvd (minpoly.isIntegrallyClosed_dvd hp hq'0) hq'_ne)
    have hsplit : q = Polynomial.C (q.coeff 0) + Polynomial.X * q.divX := by
      simp [add_comm, Polynomial.X_mul_divX_add]
    have hev : Polynomial.aeval b q = 0 := minpoly.aeval R b
    rw [hsplit, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at hev
    exact ⟨-(Polynomial.aeval b q.divX), q.coeff 0, hq0, by linear_combination -hev⟩
  have hfrac_R (z : L_B) : ∃ (b : B) (r : R), r ≠ 0 ∧
      z = algebraMap B L_B b * (algebraMap R L_B r)⁻¹ := by
    obtain ⟨num, den, hden, rfl⟩ := IsFractionRing.div_surjective (A := B) z
    obtain ⟨c, r, hr0, hbc⟩ := hdiv_R den (nonZeroDivisors.ne_zero hden)
    refine ⟨num * c, r, hr0, ?_⟩
    have hdenL : algebraMap B L_B den ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective B L_B)).mpr (nonZeroDivisors.ne_zero hden)
    have hrL : algebraMap R L_B r ≠ 0 := (map_ne_zero_iff _ hK_map).mpr hr0
    have hmul : algebraMap B L_B den * algebraMap B L_B c = algebraMap R L_B r := by
      rw [← map_mul, hbc]; rfl
    rw [div_eq_mul_inv, map_mul, mul_assoc]; congr 1
    apply mul_left_cancel₀ hdenL
    rw [mul_inv_cancel₀ hdenL, ← mul_assoc, hmul, mul_inv_cancel₀ hrL]
  have _ : FiniteDimensional K_R L_B := by
    obtain ⟨S_gen, hS_gen⟩ := (inferInstance : Module.Finite R B).fg_top
    refine Module.Finite.of_fg_top ⟨S_gen.image (algebraMap B L_B), eq_top_iff.mpr fun z _ ↦ ?_⟩
    obtain ⟨b, r, _, rfl⟩ := hfrac_R z
    obtain ⟨coeff, _, hcoeff⟩ := (Submodule.mem_span_finset).mp (hS_gen ▸ Submodule.mem_top : b ∈ _)
    have hz_eq : algebraMap B L_B b * (algebraMap R L_B r)⁻¹ =
        ∑ x ∈ S_gen, (algebraMap R K_R (coeff x) * (algebraMap R K_R r)⁻¹) • algebraMap B L_B x := by
      rw [← hcoeff, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Algebra.smul_def (R := R), map_mul, Algebra.smul_def (R := K_R), map_mul, map_inv₀]
      change algebraMap B L_B (algebraMap R B (coeff x)) * algebraMap B L_B x * (algebraMap R L_B r)⁻¹ =
        fKL (algebraMap R K_R (coeff x)) * (fKL (algebraMap R K_R r))⁻¹ * algebraMap B L_B x
      rw [show fKL (algebraMap R K_R (coeff x)) = algebraMap B L_B (algebraMap R B (coeff x)) from
          IsFractionRing.lift_algebraMap hK_map (coeff x),
        show fKL (algebraMap R K_R r) = algebraMap R L_B r from
          IsFractionRing.lift_algebraMap hK_map r]; ring
    rw [hz_eq]
    exact Submodule.sum_mem _ fun x hx ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem _ hx))
  have _ : Algebra.IsSeparable K_R L_B := inferInstance
  obtain ⟨y₀, hy₀⟩ := Field.exists_primitive_element K_R L_B
  obtain ⟨y, r_y, _, hy₀_eq⟩ := hfrac_R y₀
  have hy_prim : IntermediateField.adjoin K_R {algebraMap B L_B y} = ⊤ := by
    refine eq_top_iff.mpr (hy₀.ge.trans (IntermediateField.adjoin_le_iff.mpr fun x hx ↦ ?_))
    rw [Set.mem_singleton_iff.mp hx, hy₀_eq]
    refine mul_mem (IntermediateField.subset_adjoin K_R _ rfl) ?_
    rw [show algebraMap R L_B r_y = algebraMap K_R L_B (algebraMap R K_R r_y) from
      (IsFractionRing.lift_algebraMap hK_map r_y).symm, ← map_inv₀]
    exact IntermediateField.algebraMap_mem _ _
  let μ : Polynomial R := minpoly R y
  have hy_int : IsIntegral R y := hint.isIntegral y
  have hμ_monic : μ.Monic := minpoly.monic hy_int
  have hμ_map : μ.map (algebraMap R K_R) = minpoly K_R (algebraMap B L_B y) :=
    (minpoly.isIntegrallyClosed_eq_field_fractions K_R L_B hy_int).symm
  have hd_pos : 1 ≤ μ.natDegree := Nat.succ_le_of_lt (minpoly.natDegree_pos hy_int)
  have hsep : (μ.map (algebraMap R K_R)).Separable := by
    rw [hμ_map]; exact Algebra.IsSeparable.isSeparable K_R (algebraMap B L_B y)
  obtain ⟨U_K, V_K, hUV_K⟩ := hsep
  have hclear (q : Polynomial K_R) : ∃ (d : R) (qR : Polynomial R),
      d ≠ 0 ∧ qR.map (algebraMap R K_R) = Polynomial.C (algebraMap R K_R d) * q := by
    choose a b hb hab using fun i : Fin (q.natDegree + 1) ↦
      IsFractionRing.div_surjective (A := R) (q.coeff i.1)
    let d : R := ∏ i : Fin (q.natDegree + 1), b i
    have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero (Submonoid.prod_mem R⁰ fun i _ ↦ hb i)
    let qR : Polynomial R := ∑ i : Fin (q.natDegree + 1),
      Polynomial.C (a i * ∏ j ∈ Finset.univ.erase i, b j) * Polynomial.X ^ i.1
    refine ⟨d, qR, hd0, ?_⟩
    ext n
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    have hcoeff_sum : qR.coeff n = ∑ i : Fin (q.natDegree + 1),
        (Polynomial.C (a i * ∏ j ∈ Finset.univ.erase i, b j) * Polynomial.X ^ i.1).coeff n :=
      map_sum (Polynomial.lcoeff R n) _ _
    by_cases hn : n < q.natDegree + 1
    · let idx : Fin (q.natDegree + 1) := ⟨n, hn⟩
      rw [hcoeff_sum, Finset.sum_eq_single idx]
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one, map_mul,
          ← hab idx, show d = b idx * ∏ j ∈ Finset.univ.erase idx, b j from
            (Finset.mul_prod_erase Finset.univ b (Finset.mem_univ idx)).symm, map_mul]
        have hb0 : algebraMap R K_R (b idx) ≠ 0 :=
          IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (hb idx)
        field_simp [hb0]
      · intro j _ hj
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          ite_eq_right (fun h ↦ hj (Fin.ext h.symm)), mul_zero]
      · intro h; exact absurd (Finset.mem_univ idx) h
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := q) (by omega), hcoeff_sum,
        Finset.sum_eq_zero fun j _ ↦ by
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by omega), mul_zero],
        map_zero, mul_zero]
  obtain ⟨dU, UR, hdU0, hUR⟩ := hclear U_K
  obtain ⟨dV, VR, hdV0, hVR⟩ := hclear V_K
  let D_disc : R := dU * dV
  let U : Polynomial R := Polynomial.C dV * UR
  let V : Polynomial R := Polynomial.C dU * VR
  have hbezout : U * μ + V * Polynomial.derivative μ = Polynomial.C D_disc := by
    apply Polynomial.map_injective (algebraMap R K_R) (IsFractionRing.injective R K_R)
    have hU_map : U.map (algebraMap R K_R) = Polynomial.C (algebraMap R K_R D_disc) * U_K := by
      dsimp only [U, D_disc]; rw [Polynomial.map_mul, Polynomial.map_C, hUR, map_mul,
        Polynomial.C_mul]; ring
    have hV_map : V.map (algebraMap R K_R) = Polynomial.C (algebraMap R K_R D_disc) * V_K := by
      dsimp only [V, D_disc]; rw [Polynomial.map_mul, Polynomial.map_C, hVR, map_mul,
        Polynomial.C_mul]; ring
    rw [Polynomial.map_add, Polynomial.map_mul (p := U) (q := μ),
      Polynomial.map_mul (p := V) (q := Polynomial.derivative μ), Polynomial.map_C,
      ← Polynomial.derivative_map, hU_map, hV_map]
    calc Polynomial.C (algebraMap R K_R D_disc) * U_K * Polynomial.map (algebraMap R K_R) μ +
            Polynomial.C (algebraMap R K_R D_disc) * V_K *
              Polynomial.derivative (Polynomial.map (algebraMap R K_R) μ)
        = Polynomial.C (algebraMap R K_R D_disc) *
            (U_K * Polynomial.map (algebraMap R K_R) μ +
              V_K * Polynomial.derivative (Polynomial.map (algebraMap R K_R) μ)) := by ring
      _ = Polynomial.C (algebraMap R K_R D_disc) := by rw [hUV_K, mul_one]
  obtain ⟨S_gen, hS_gen⟩ := (inferInstance : Module.Finite R B).fg_top
  have hgen_poly (b : B) : ∃ (c : R) (P : Polynomial R),
      c ≠ 0 ∧ algebraMap R B c * b = Polynomial.eval₂ (algebraMap R B) y P := by
    have hmem : algebraMap B L_B b ∈ Algebra.adjoin K_R {algebraMap B L_B y} := by
      have h1 : algebraMap B L_B b ∈ (IntermediateField.adjoin K_R {algebraMap B L_B y}).toSubalgebra :=
        hy_prim ▸ IntermediateField.mem_top
      have hy_alg : IsAlgebraic K_R (algebraMap B L_B y) :=
        ((Algebra.IsIntegral.of_finite K_R L_B).isIntegral _).isAlgebraic
      rwa [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hy_alg] at h1
    have hq_ex : ∃ q : Polynomial K_R, Polynomial.eval₂ fKL (algebraMap B L_B y) q = algebraMap B L_B b :=
      Algebra.adjoin_induction
        (p := fun x _ ↦ ∃ q : Polynomial K_R, Polynomial.eval₂ fKL (algebraMap B L_B y) q = x)
        (fun x hx ↦ ⟨Polynomial.X, by rw [Polynomial.eval₂_X, Set.mem_singleton_iff.mp hx]⟩)
        (fun r ↦ ⟨Polynomial.C r, by rw [Polynomial.eval₂_C]; rfl⟩)
        (fun _ _ _ _ ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ ↦ ⟨q₁ + q₂, by rw [Polynomial.eval₂_add, h₁, h₂]⟩)
        (fun _ _ _ _ ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ ↦ ⟨q₁ * q₂, by rw [Polynomial.eval₂_mul, h₁, h₂]⟩) hmem
    obtain ⟨q, hq⟩ := hq_ex
    obtain ⟨c, P, hc0, hP⟩ := hclear q
    refine ⟨c, P, hc0, IsFractionRing.injective B L_B ?_⟩
    have hf_eq : (algebraMap B L_B).comp (algebraMap R B) = fKL.comp (algebraMap R K_R) :=
      RingHom.ext fun r ↦ (hfl r).symm
    have he1 : algebraMap B L_B (Polynomial.eval₂ (algebraMap R B) y P) =
        Polynomial.eval₂ fKL (algebraMap B L_B y) (P.map (algebraMap R K_R)) := by
      rw [Polynomial.eval₂_map, ← hf_eq]; exact Polynomial.hom_eval₂ P (algebraMap R B) (algebraMap B L_B) y
    have he2 : Polynomial.eval₂ fKL (algebraMap B L_B y) (P.map (algebraMap R K_R)) =
        fKL (algebraMap R K_R c) * Polynomial.eval₂ fKL (algebraMap B L_B y) q := by
      rw [hP]; exact (Polynomial.eval₂_mul fKL (algebraMap B L_B y)).trans (by rw [Polynomial.eval₂_C])
    calc algebraMap B L_B (algebraMap R B c * b)
        = algebraMap B L_B (algebraMap R B c) * algebraMap B L_B b := map_mul _ _ _
      _ = fKL (algebraMap R K_R c) * Polynomial.eval₂ fKL (algebraMap B L_B y) q :=
          congr_arg₂ (· * ·) (hfl c).symm hq.symm
      _ = algebraMap B L_B (Polynomial.eval₂ (algebraMap R B) y P) := (he1.trans he2).symm
  choose c_b P_b hcb0 hcb_eq using fun b : S_gen ↦ hgen_poly b.1
  let c_cond : R := ∏ b : S_gen, c_b b
  have hc_cond_ne : c_cond ≠ 0 := Finset.prod_ne_zero_iff.mpr fun b _ ↦ hcb0 b
  have hcond : ∀ b : B, ∃ P : Polynomial R,
      algebraMap R B c_cond * b = Polynomial.eval₂ (algebraMap R B) y P := by
    intro b
    obtain ⟨coeff, _, hcoeff⟩ := (Submodule.mem_span_finset).mp (hS_gen ▸ Submodule.mem_top : b ∈ _)
    refine ⟨∑ x ∈ S_gen.attach, Polynomial.C (coeff x.1 * ∏ z ∈ Finset.univ.erase x, c_b z) * P_b x, ?_⟩
    rw [← hcoeff, Finset.mul_sum,
      show Polynomial.eval₂ (algebraMap R B) y
          (∑ x ∈ S_gen.attach, Polynomial.C (coeff x.1 * ∏ z ∈ Finset.univ.erase x, c_b z) * P_b x) =
        ∑ x ∈ S_gen.attach, Polynomial.eval₂ (algebraMap R B) y
          (Polynomial.C (coeff x.1 * ∏ z ∈ Finset.univ.erase x, c_b z) * P_b x) from
          map_sum (Polynomial.eval₂RingHom (algebraMap R B) y) _ _,
      ← Finset.sum_attach S_gen]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, ← hcb_eq x, Algebra.smul_def, map_mul,
      show c_cond = c_b x * ∏ z ∈ Finset.univ.erase x, c_b z from
        (Finset.mul_prod_erase Finset.univ c_b (Finset.mem_univ x)).symm, map_mul]; ring
  exact ⟨y, μ, U, V, D_disc, c_cond, hμ_monic, hd_pos,
    (Polynomial.aeval_def y μ).symm.trans (minpoly.aeval R y),
    fun Q hQ ↦ minpoly.isIntegrallyClosed_dvd hy_int ((Polynomial.aeval_def y Q).trans hQ),
    mul_ne_zero hdU0 hdV0, hbezout, hc_cond_ne, hcond⟩

/-- Existence of `PrimitiveConductorData ι` for any injective module-finite `ι : ℂ[X₁..X_g] →ₐ[ℂ] B`. -/
theorem exists_primitiveConductorData [IsDomain B] (ι : MvPolynomial (Fin g) ℂ →ₐ[ℂ] B)
    (hι_inj : Function.Injective ι)
    (hfin : letI : Algebra (MvPolynomial (Fin g) ℂ) B := ι.toRingHom.toAlgebra
      Module.Finite (MvPolynomial (Fin g) ℂ) B) :
    Nonempty (PrimitiveConductorData ι) := by
  let _ : Algebra (MvPolynomial (Fin g) ℂ) B := ι.toRingHom.toAlgebra
  have _ : FaithfulSMul (MvPolynomial (Fin g) ℂ) B :=
    (faithfulSMul_iff_algebraMap_injective (MvPolynomial (Fin g) ℂ) B).mpr hι_inj
  have _ : CharZero (FractionRing (MvPolynomial (Fin g) ℂ)) := charZero_of_injective_algebraMap (R := ℂ)
    (by
      let _ : Algebra ℂ (FractionRing (MvPolynomial (Fin g) ℂ)) :=
        ((algebraMap (MvPolynomial (Fin g) ℂ) _).comp MvPolynomial.C).toAlgebra
      exact (IsFractionRing.injective (MvPolynomial (Fin g) ℂ) _).comp (MvPolynomial.C_injective (Fin g) ℂ))
  obtain ⟨y, μ, U, V, D_disc, c_cond, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    exists_primitiveConductor_core (R := MvPolynomial (Fin g) ℂ) (B := B)
  exact ⟨⟨y, μ, h1, h2, h3, h4, U, V, D_disc, h5, h6, c_cond, h7, h8⟩⟩

/-- For `t : Fin g → ℂ` with `c_cond(t) ≠ 0` and a root `λ` of `μ_t`, constructs the unique
`ℂ`-algebra hom `p : B →ₐ[ℂ] ℂ` lying over `t` with `p y = λ`. -/
def PrimitiveConductorData.pointOverRoot {ι : MvPolynomial (Fin g) ℂ →ₐ[ℂ] B}
    (P : PrimitiveConductorData ι) (t : Fin g → ℂ)
    (hct : MvPolynomial.eval t P.c_cond ≠ 0) {lam : ℂ}
    (hlam : (P.μ.map (MvPolynomial.eval t)).eval lam = 0) :
    B →ₐ[ℂ] ℂ := by
  let ev_t : MvPolynomial (Fin g) ℂ →+* ℂ := MvPolynomial.eval t
  have hwell (Q₁ Q₂ : Polynomial (MvPolynomial (Fin g) ℂ))
      (heq : Polynomial.eval₂ ι.toRingHom P.y Q₁ = Polynomial.eval₂ ι.toRingHom P.y Q₂) :
      (Q₁.map ev_t).eval lam = (Q₂.map ev_t).eval lam := by
    have hQ0 : Polynomial.eval₂ ι.toRingHom P.y (Q₁ - Q₂) = 0 := by
      rw [Polynomial.eval₂_sub, heq, sub_self]
    obtain ⟨S, hS⟩ := P.hμ_min (Q₁ - Q₂) hQ0
    have h1 := congrArg (fun q : Polynomial (MvPolynomial (Fin g) ℂ) ↦ (q.map ev_t).eval lam) hS
    simp only [Polynomial.map_sub, Polynomial.eval_sub, Polynomial.map_mul, Polynomial.eval_mul] at h1
    rw [show (P.μ.map ev_t).eval lam = 0 from hlam, zero_mul] at h1
    exact sub_eq_zero.mp h1
  let f : B → ℂ := fun b ↦ (((P.hcond b).choose).map ev_t).eval lam / ev_t P.c_cond
  have hf_eq (b : B) (Q : Polynomial (MvPolynomial (Fin g) ℂ))
      (hQ : ι P.c_cond * b = Polynomial.eval₂ ι.toRingHom P.y Q) :
      f b = (Q.map ev_t).eval lam / ev_t P.c_cond := by
    dsimp only [f]
    rw [hwell (P.hcond b).choose Q ((P.hcond b).choose_spec.symm.trans hQ)]
  refine
    { toFun := f
      map_one' := by rw [hf_eq 1 (Polynomial.C P.c_cond) (by simp)]; simp [ev_t, div_self hct]
      map_zero' := by rw [hf_eq 0 0 (by simp)]; simp
      map_add' := fun b₁ b₂ ↦ by
        obtain ⟨Q₁, hQ₁⟩ := P.hcond b₁; obtain ⟨Q₂, hQ₂⟩ := P.hcond b₂
        rw [hf_eq b₁ Q₁ hQ₁, hf_eq b₂ Q₂ hQ₂,
          hf_eq (b₁ + b₂) (Q₁ + Q₂) (by rw [mul_add, hQ₁, hQ₂, Polynomial.eval₂_add]),
          Polynomial.map_add, Polynomial.eval_add, add_div]
      map_mul' := fun b₁ b₂ ↦ by
        obtain ⟨Q₁, hQ₁⟩ := P.hcond b₁; obtain ⟨Q₂, hQ₂⟩ := P.hcond b₂
        obtain ⟨Q₁₂, hQ₁₂⟩ := P.hcond (b₁ * b₂)
        have heq : Polynomial.eval₂ ι.toRingHom P.y (Polynomial.C P.c_cond * Q₁₂) =
            Polynomial.eval₂ ι.toRingHom P.y (Q₁ * Q₂) := by
          rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_mul, ← hQ₁, ← hQ₂, ← hQ₁₂]
          change ι P.c_cond * (ι P.c_cond * (b₁ * b₂)) = ι P.c_cond * b₁ * (ι P.c_cond * b₂); ring
        have hval := hwell (Polynomial.C P.c_cond * Q₁₂) (Q₁ * Q₂) heq
        simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C] at hval
        rw [hf_eq b₁ Q₁ hQ₁, hf_eq b₂ Q₂ hQ₂, hf_eq (b₁ * b₂) Q₁₂ hQ₁₂]
        have hct' : ev_t P.c_cond ≠ 0 := hct; field_simp [hct']; linear_combination hval
      commutes' := fun c ↦ by
        rw [hf_eq (algebraMap ℂ B c) (Polynomial.C (P.c_cond * MvPolynomial.C c)) (by
          rw [Polynomial.eval₂_C, map_mul]
          change ι P.c_cond * algebraMap ℂ B c = ι P.c_cond * ι (algebraMap ℂ (MvPolynomial (Fin g) ℂ) c)
          rw [ι.commutes])]
        simp [ev_t, mul_div_cancel_left₀ _ hct] }

lemma PrimitiveConductorData.pointOverRoot_ι {ι : MvPolynomial (Fin g) ℂ →ₐ[ℂ] B}
    (P : PrimitiveConductorData ι) (t : Fin g → ℂ)
    (hct : MvPolynomial.eval t P.c_cond ≠ 0) {lam : ℂ}
    (hlam : (P.μ.map (MvPolynomial.eval t)).eval lam = 0) (Q : MvPolynomial (Fin g) ℂ) :
    P.pointOverRoot t hct hlam (ι Q) = MvPolynomial.eval t Q := by
  let ev_t : MvPolynomial (Fin g) ℂ →+* ℂ := MvPolynomial.eval t
  have hQ : ι P.c_cond * ι Q = Polynomial.eval₂ ι.toRingHom P.y (Polynomial.C (P.c_cond * Q)) := by
    rw [Polynomial.eval₂_C, map_mul]; rfl
  change (((P.hcond (ι Q)).choose).map ev_t).eval lam / ev_t P.c_cond = ev_t Q
  have h0 : Polynomial.eval₂ ι.toRingHom P.y ((P.hcond (ι Q)).choose - Polynomial.C (P.c_cond * Q)) = 0 := by
    rw [Polynomial.eval₂_sub, ← (P.hcond (ι Q)).choose_spec, ← hQ, sub_self]
  obtain ⟨S, hS⟩ := P.hμ_min _ h0
  have h1 := congrArg (fun q : Polynomial (MvPolynomial (Fin g) ℂ) ↦ (q.map ev_t).eval lam) hS
  simp only [Polynomial.map_sub, Polynomial.eval_sub, Polynomial.map_mul, Polynomial.eval_mul,
    Polynomial.map_C, Polynomial.eval_C, map_mul] at h1
  rw [show (P.μ.map ev_t).eval lam = 0 from hlam, zero_mul, sub_eq_zero] at h1
  rw [h1, mul_div_cancel_left₀ _ hct]

lemma PrimitiveConductorData.pointOverRoot_y {ι : MvPolynomial (Fin g) ℂ →ₐ[ℂ] B}
    (P : PrimitiveConductorData ι) (t : Fin g → ℂ)
    (hct : MvPolynomial.eval t P.c_cond ≠ 0) {lam : ℂ}
    (hlam : (P.μ.map (MvPolynomial.eval t)).eval lam = 0) :
    P.pointOverRoot t hct hlam P.y = lam := by
  let ev_t : MvPolynomial (Fin g) ℂ →+* ℂ := MvPolynomial.eval t
  have hQ : ι P.c_cond * P.y = Polynomial.eval₂ ι.toRingHom P.y (Polynomial.C P.c_cond * Polynomial.X) := by
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]; rfl
  change (((P.hcond P.y).choose).map ev_t).eval lam / ev_t P.c_cond = lam
  have h0 : Polynomial.eval₂ ι.toRingHom P.y
      ((P.hcond P.y).choose - Polynomial.C P.c_cond * Polynomial.X) = 0 := by
    rw [Polynomial.eval₂_sub, ← (P.hcond P.y).choose_spec, ← hQ, sub_self]
  obtain ⟨S, hS⟩ := P.hμ_min _ h0
  have h1 := congrArg (fun q : Polynomial (MvPolynomial (Fin g) ℂ) ↦ (q.map ev_t).eval lam) hS
  simp only [Polynomial.map_sub, Polynomial.eval_sub, Polynomial.map_mul, Polynomial.eval_mul,
    Polynomial.map_C, Polynomial.eval_C, Polynomial.map_X, Polynomial.eval_X] at h1
  rw [show (P.μ.map ev_t).eval lam = 0 from hlam, zero_mul, sub_eq_zero] at h1
  rw [h1, mul_div_cancel_left₀ _ hct]

lemma PrimitiveConductorData.point_eq_of_coord_and_y {ι : MvPolynomial (Fin g) ℂ →ₐ[ℂ] B}
    (P : PrimitiveConductorData ι) {t : Fin g → ℂ} (hct : MvPolynomial.eval t P.c_cond ≠ 0)
    {p₁ p₂ : B →ₐ[ℂ] ℂ}
    (hp₁ : ∀ Q, p₁ (ι Q) = MvPolynomial.eval t Q)
    (hp₂ : ∀ Q, p₂ (ι Q) = MvPolynomial.eval t Q)
    (hy : p₁ P.y = p₂ P.y) : p₁ = p₂ := by
  ext b
  obtain ⟨Q, hQ⟩ := P.hcond b
  have h1 := congrArg p₁.toRingHom hQ
  have h2 := congrArg p₂.toRingHom hQ
  rw [map_mul, show p₁.toRingHom (ι P.c_cond) = MvPolynomial.eval t P.c_cond from hp₁ _,
    Polynomial.hom_eval₂] at h1
  rw [map_mul, show p₂.toRingHom (ι P.c_cond) = MvPolynomial.eval t P.c_cond from hp₂ _,
    Polynomial.hom_eval₂] at h2
  have hcomp : p₁.toRingHom.comp ι.toRingHom = p₂.toRingHom.comp ι.toRingHom :=
    RingHom.ext fun Q ↦ (hp₁ Q).trans (hp₂ Q).symm
  rw [hcomp, show p₁.toRingHom P.y = p₂.toRingHom P.y from hy] at h1
  exact mul_left_cancel₀ hct (h1.trans h2.symm)

end PrimitiveConductor

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
