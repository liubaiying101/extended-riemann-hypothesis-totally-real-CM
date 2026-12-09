module

public import Lib.HilbertGalois.BaseChange.QuatGlobalNormHelpers
public import Mathlib.Algebra.QuadraticAlgebra.Basic
import Lib.ClassField.Global.AlbertBrauerHasseNoether
import Lib.ClassField.Global.NormTheorems
import Lib.HilbertGalois.BaseChange.BaseChangeQuatDefs
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension
import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.TypeStar
import TauCeti.FieldTheory.Galois.Abelian.Basic

/-!
# Embedding CM quadratic fields into totally definite quaternion algebras

Local-global embedding criterion needed for descending twisted norms from `D ⊗_F L` to `D`:
* `not_isSquare_of_totally_neg`, `isTotallyComplex_quadraticAlgebra`,
  `algebra_norm_quadraticAlgebra`: `QuadraticAlgebra K d 0` is a totally complex quadratic field
  when `d` is totally negative.
* `exists_sq_sub_mul_sq_eq_of_split`: in a split quaternion algebra `(a, b)_K ≃ₐ M₂(K)`, `b` is a
  norm `x² - a y²`.
* `exists_pure_im_quatImSq_eq`: a totally definite quaternion algebra `D` over a totally real
  number field `F` split at every finite place contains a pure-imaginary element with
  `quatImSq y = d` for every totally negative `d ∈ F` (via `New.hasse_norm` on
  `F(√d, √a) / F(√d)`).
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section QuadEmbedding

/-- A totally negative element of a totally real number field is not a square. -/
theorem not_isSquare_of_totally_neg {K : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] {d : K} (hd : ∀ ψ : K →+* ℝ, ψ d < 0) :
    ¬ IsSquare d := by
  rintro ⟨r, rfl⟩
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  let ψ : K →+* ℝ := InfinitePlace.embedding_of_isReal (NumberField.IsTotallyReal.isReal w)
  have hlt : ψ (r * r) < 0 := hd ψ
  rw [map_mul] at hlt
  linarith [mul_self_nonneg (ψ r)]

/-- Adjoining a square root of a totally negative element to a totally real number field yields a
totally complex field. -/
theorem isTotallyComplex_quadraticAlgebra {K : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] {d : K} (hd : ∀ ψ : K →+* ℝ, ψ d < 0)
    [Fact (¬ IsSquare d)] :
    NumberField.IsTotallyComplex (QuadraticAlgebra K d 0) := by
  refine ⟨fun v ↦ InfinitePlace.not_isReal_iff_isComplex.mp fun hv ↦ ?_⟩
  let φ : QuadraticAlgebra K d 0 →+* ℝ := InfinitePlace.embedding_of_isReal hv
  have hsq : φ QuadraticAlgebra.omega * φ QuadraticAlgebra.omega = φ (algebraMap K _ d) := by
    rw [← map_mul, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
    simp
  have hlt : φ (algebraMap K _ d) < 0 := hd (φ.comp (algebraMap K (QuadraticAlgebra K d 0)))
  linarith [mul_self_nonneg (φ QuadraticAlgebra.omega)]

/-- The field norm on `QuadraticAlgebra K a 0` is `z.re² - a * z.im²`. -/
theorem algebra_norm_quadraticAlgebra {K : Type*} [Field K] {a : K} [Fact (¬ IsSquare a)]
    (z : QuadraticAlgebra K a 0) :
    Algebra.norm K z = z.re ^ 2 - a * z.im ^ 2 := by
  rw [Algebra.norm_apply]
  have hlm : Algebra.lmul K (QuadraticAlgebra K a 0) z =
      DistribSMul.toLinearMap K (QuadraticAlgebra K a 0) z := rfl
  rw [hlm, QuadraticAlgebra.det_toLinearMap_eq_norm, QuadraticAlgebra.norm_def]
  ring

/-- In a split quaternion algebra `ℍ[K, a, b] ≃ₐ[K] M₂(K)` over a field of characteristic `≠ 2`,
`b` is represented by the binary norm form `x² - a y²`. -/
theorem exists_sq_sub_mul_sq_eq_of_split {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (φ : ℍ[K, a, b] ≃ₐ[K] Matrix (Fin 2) (Fin 2) K) :
    ∃ x y : K, x ^ 2 - a * y ^ 2 = b := by
  have _ := hb
  let I : Matrix (Fin 2) (Fin 2) K := φ quatUnitI
  let J : Matrix (Fin 2) (Fin 2) K := φ quatUnitJ
  have hI2 : I * I = a • (1 : Matrix (Fin 2) (Fin 2) K) := by
    have h1 : (quatUnitI : ℍ[K, a, b]) * quatUnitI = algebraMap K _ a := by
      ext <;> simp [quatUnitI]
    rw [← map_mul, h1, φ.commutes, Algebra.algebraMap_eq_smul_one]
  have hJ2 : J * J = b • (1 : Matrix (Fin 2) (Fin 2) K) := by
    have h1 : (quatUnitJ : ℍ[K, a, b]) * quatUnitJ = algebraMap K _ b := by
      ext <;> simp [quatUnitJ]
    rw [← map_mul, h1, φ.commutes, Algebra.algebraMap_eq_smul_one]
  have hJI : J * I = -(I * J) := by
    have h1 : (quatUnitJ : ℍ[K, a, b]) * quatUnitI = -(quatUnitI * quatUnitJ) := by
      ext <;> simp [quatUnitI, quatUnitJ]
    rw [← map_mul, h1, map_neg, map_mul]
  by_cases hI10 : I 1 0 = 0
  · have hu2 : I 0 0 ^ 2 = a := by
      have h00 := congrFun (congrFun hI2 0) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two, hI10, sq] using h00
    have hu : I 0 0 ≠ 0 := fun h ↦ ha (by rw [← hu2, h, zero_pow two_ne_zero])
    refine ⟨(b + 1) / 2, (b - 1) / (2 * I 0 0), ?_⟩
    have hid : ((b + 1) / 2) ^ 2 - I 0 0 ^ 2 * ((b - 1) / (2 * I 0 0)) ^ 2 = b := by
      field_simp [h2, hu]; ring
    simpa [hu2] using hid
  · let e : Fin 2 → K := ![1, 0]
    let y : K := J 1 0 / I 1 0
    let x : K := J 0 0 - y * I 0 0
    have hJe : J *ᵥ e = x • e + y • (I *ᵥ e) := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Fin.sum_univ_two, e, Matrix.cons_val_zero, Matrix.cons_val_one]
      fin_cases i
      · simp [x]
      · simp [y, hI10]
    have hJJ : (J * J) *ᵥ e = (x ^ 2 - a * y ^ 2) • e := by
      calc (J * J) *ᵥ e = J *ᵥ (J *ᵥ e) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = J *ᵥ (x • e + y • (I *ᵥ e)) := by rw [hJe]
        _ = x • (J *ᵥ e) + y • ((J * I) *ᵥ e) := by
            simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
        _ = x • (x • e + y • (I *ᵥ e)) - y • (I *ᵥ (x • e + y • (I *ᵥ e))) := by
            rw [hJe, hJI, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, smul_neg, sub_eq_add_neg, hJe]
        _ = (x ^ 2) • e + (x * y) • (I *ᵥ e) -
              ((y * x) • (I *ᵥ e) + (y * y) • ((I * I) *ᵥ e)) := by
            simp only [Matrix.mulVec_add, Matrix.mulVec_smul, smul_add, smul_smul,
              Matrix.mulVec_mulVec, sq]
        _ = (x ^ 2 - a * y ^ 2) • e := by
            rw [hI2, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
            ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have h0 := congrFun hJJ 0
    rw [hJ2, Matrix.smul_mulVec, Matrix.one_mulVec] at h0
    simp only [Pi.smul_apply, smul_eq_mul, e, Matrix.cons_val_zero, mul_one] at h0
    exact ⟨x, y, h0.symm⟩

/-- **Global embedding of totally negative quadratics into `D`**: if `D` is totally definite over
totally real `F` and split at every finite place, then every totally negative `d ∈ F` equals
`quatImSq y` for some pure-imaginary `y ∈ D`. -/
theorem exists_pure_im_quatImSq_eq {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (D : QuatAlg F) (hD : D.IsDefiniteQuat)
    (φ : ∀ u : New.FinPlace F,
      D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    {d : F} (hd : ∀ ψ : F →+* ℝ, ψ d < 0) :
    ∃ y : D.Carrier, y.re = 0 ∧ quatImSq y = d := by
  have : Fact (¬ IsSquare d) := ⟨not_isSquare_of_totally_neg hd⟩
  let E := QuadraticAlgebra F d 0
  have : IsScalarTower ℚ F E := IsScalarTower.of_algebraMap_eq' rfl
  have : NumberField E := NumberField.of_module_finite F E
  have : NumberField.IsTotallyComplex E := isTotallyComplex_quadraticAlgebra hd
  by_cases ha_sq : IsSquare (algebraMap F E D.a)
  · rcases ha_sq with ⟨z, hz⟩
    have hre : z.re * z.re + d * z.im * z.im = D.a := by
      have := congrArg QuadraticAlgebra.re hz
      simp [E, QuadraticAlgebra.re_mul] at this
      exact this.symm
    have him : z.re * z.im = 0 := by
      have := congrArg QuadraticAlgebra.im hz
      simp [E, QuadraticAlgebra.im_mul] at this
      linear_combination -this / 2
    rcases mul_eq_zero.mp him with hzr | hzi
    · have hdz : d * z.im ^ 2 = D.a := by linear_combination hre + (-z.re) * hzr
      have hzim : z.im ≠ 0 := fun h ↦ D.ha (by rw [← hdz, h]; simp)
      refine ⟨⟨0, z.im⁻¹, 0, 0⟩, rfl, ?_⟩
      simp only [quatImSq, mul_zero, zero_pow two_ne_zero, add_zero, sub_zero]
      field_simp
      rw [← hdz]; ring
    · exfalso
      obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
      let ψ : F →+* ℝ := InfinitePlace.embedding_of_isReal (NumberField.IsTotallyReal.isReal w)
      have ha_neg : ψ D.a < 0 := (map_a_b_neg_of_isDefiniteQuat D hD ψ).1
      have hsq : z.re * z.re = D.a := by linear_combination hre + (-d * z.im) * hzi
      have hψ := congrArg ψ hsq
      rw [map_mul] at hψ
      linarith [mul_self_nonneg (ψ z.re)]
  · have : Fact (¬ IsSquare (algebraMap F E D.a)) := ⟨ha_sq⟩
    let M := QuadraticAlgebra E (algebraMap F E D.a) 0
    have : IsScalarTower ℚ E M := IsScalarTower.of_algebraMap_eq' rfl
    have : NumberField M := NumberField.of_module_finite E M
    let bE : Eˣ := Units.mk0 (algebraMap F E D.b)
      ((map_ne_zero_iff (algebraMap F E) (algebraMap F E).injective).mpr D.hb)
    have hb_pos : New.IsTotallyPositive bE.val :=
      New.Cohomology.isTotallyPositive_of_isTotallyComplex bE.val
    have h_loc : ∀ v : New.FinPlace E,
        algebraMap E (New.LocField v) bE.val ∈ closure
          (Set.range fun z : M ↦ algebraMap E (New.LocField v) (Algebra.norm E z)) := by
      intro v
      let φ_v := baseChangeFinSplit D (u := v.below F) rfl (φ (v.below F))
      have ha_v : algebraMap E (New.LocField v) (baseChangeQuat D E).a ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap E (New.LocField v)).injective).mpr (baseChangeQuat D E).ha
      have hb_v : algebraMap E (New.LocField v) (baseChangeQuat D E).b ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap E (New.LocField v)).injective).mpr (baseChangeQuat D E).hb
      obtain ⟨x_v, y_v, hxy⟩ := exists_sq_sub_mul_sq_eq_of_split
        (two_ne_zero : (2 : New.LocField v) ≠ 0) ha_v hb_v φ_v
      let g : E → New.LocField v := algebraMap E (New.LocField v)
      let f : New.LocField v × New.LocField v → New.LocField v :=
        fun p ↦ p.1 ^ 2 - g (algebraMap F E D.a) * p.2 ^ 2
      have hf_cont : Continuous f := by fun_prop
      have hd_prod : DenseRange (Prod.map g g) :=
        (denseRange_algebraMap (R := 𝓞 E) (K := E) (v := v)).prodMap
          (denseRange_algebraMap (R := 𝓞 E) (K := E) (v := v))
      have hmem : f (x_v, y_v) ∈ closure (f '' Set.range (Prod.map g g)) :=
        map_mem_closure hf_cont (hd_prod.closure_range ▸ Set.mem_univ (x_v, y_v))
          (fun _ hx ↦ Set.mem_image_of_mem f hx)
      have hsub : f '' Set.range (Prod.map g g) ⊆
          Set.range fun z : M ↦ g (Algebra.norm E z) := by
        rintro _ ⟨_, ⟨⟨r, s⟩, rfl⟩, rfl⟩
        refine ⟨⟨r, s⟩, ?_⟩
        change g (Algebra.norm E (⟨r, s⟩ : M)) = f (Prod.map g g (r, s))
        rw [algebra_norm_quadraticAlgebra]
        simp [f, g]
      have hfeq : f (x_v, y_v) = g bE.val := by
        simpa [f, g, bE, baseChangeQuat] using hxy
      change g bE.val ∈ _
      rw [← hfeq]
      exact closure_mono hsub hmem
    obtain ⟨w, hw⟩ := New.hasse_norm (K := E) (L := M) bE h_loc hb_pos
    have hnorm : w.val.re ^ 2 - algebraMap F E D.a * w.val.im ^ 2 = algebraMap F E D.b := by
      have := congrArg Units.val hw
      simp only [Units.coe_map, bE, Units.val_mk0] at this
      rwa [algebra_norm_quadraticAlgebra] at this
    let α₀ : F := w.val.re.re
    let α₁ : F := w.val.re.im
    let β₀ : F := w.val.im.re
    let β₁ : F := w.val.im.im
    have h1 : α₀ ^ 2 + d * α₁ ^ 2 - D.a * β₀ ^ 2 - D.a * d * β₁ ^ 2 = D.b := by
      have := congrArg QuadraticAlgebra.re hnorm
      simp [E, sq] at this
      linear_combination this
    have h2 : α₀ * α₁ = D.a * β₀ * β₁ := by
      have := congrArg QuadraticAlgebra.im hnorm
      simp [E, sq] at this
      linear_combination this / 2
    let Δ : F := α₁ ^ 2 - D.a * β₁ ^ 2
    have hΔ : Δ ≠ 0 := by
      intro hΔ0
      obtain ⟨u⟩ := (inferInstance : Nonempty (InfinitePlace F))
      let ψ : F →+* ℝ := InfinitePlace.embedding_of_isReal (NumberField.IsTotallyReal.isReal u)
      obtain ⟨ha_neg, hb_neg⟩ := map_a_b_neg_of_isDefiniteQuat D hD ψ
      have hψΔ : ψ α₁ ^ 2 + (-ψ D.a) * ψ β₁ ^ 2 = 0 := by
        have := congrArg ψ hΔ0
        simp only [Δ, map_sub, map_pow, map_mul, map_zero] at this
        linarith
      have hψα₁ : ψ α₁ = 0 := by nlinarith [sq_nonneg (ψ α₁), sq_nonneg (ψ β₁)]
      have hψβ₁ : ψ β₁ = 0 := by
        rw [hψα₁, zero_pow two_ne_zero, zero_add, mul_eq_zero] at hψΔ
        simpa using hψΔ.resolve_left (by linarith)
      have hα₁ : α₁ = 0 := ψ.injective (by simpa using hψα₁)
      have hβ₁ : β₁ = 0 := ψ.injective (by simpa using hψβ₁)
      have hb_eq : D.b = α₀ ^ 2 - D.a * β₀ ^ 2 := by
        rw [hα₁, hβ₁] at h1
        linear_combination -h1
      have hψb := congrArg ψ hb_eq
      simp only [map_sub, map_pow, map_mul] at hψb
      nlinarith [sq_nonneg (ψ α₀), sq_nonneg (ψ β₀)]
    refine ⟨⟨0, (α₀ * β₁ - α₁ * β₀) / Δ, α₁ / Δ, β₁ / Δ⟩, rfl, ?_⟩
    simp only [quatImSq]
    field_simp [hΔ]
    rw [← h1]
    dsimp only [Δ]
    linear_combination (α₀ * α₁ - D.a * β₀ * β₁) * h2

end QuadEmbedding

end Lib.HilbertGalois.BaseChange
