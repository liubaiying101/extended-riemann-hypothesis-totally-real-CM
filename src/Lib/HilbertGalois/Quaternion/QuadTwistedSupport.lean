module

public import Lib.HilbertGalois.Quaternion.OddDetVanishing
public import Lib.HilbertGalois.Quaternion.QuadTwistedActionBase
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.TypeStar

/-!
# `σ`-transport of valuations and vanishing of twisted central / parabolic terms

Let `w₁, w₂` be places of `F₀ = F(√d)` swapped by `σ` (`hwσ : comap σ w₁ = w₂`).

* `valued_quadSigmaAdele`, `detOrdAt_quadSigmaGL2Adele`: `σ` on adeles moves the `w₂`-component to
  the `w₁`-component without changing valuations.
* `quadSigmaGL2Adele_scalarGL`, `quadSigmaGL2Adele_diagEmb`: compatibility of `σ` with scalars and
  with the diagonal embedding.
* `exists_scalar_mul_of_charProj_conv_ne_zero`: the support of `e_ψ ⋆ φ` is contained in
  `(central ideles) · supp φ`.
* `charProj_conv_twisted_eq_zero`: under the trace-unit hypothesis `htr₀` of the twisted Bergman
  trace formula, `e_ψ ⋆ φ₀` vanishes at `q⁻¹ γ σ(q)` and at `σ(q)⁻¹ γ q` for every twisted-central or
  twisted-parabolic `γ ∈ GL₂(F₀)`.
-/

@[expose] public section
noncomputable section

open Complex NumberField Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

/-- The support of `e_ψ ⋆ φ` lies in `(central ideles) · supp φ`. -/
theorem exists_scalar_mul_of_charProj_conv_ne_zero {E : Type*} [Field E] [NumberField E]
    {𝔪 : (Ideal (𝓞 E))⁰} (ψ : NarrowRayClassGroup 𝔪 →* ℂˣ)
    (rep : NarrowRayClassGroup 𝔪 → idealsPrimeTo (narrowRayModulus 𝔪))
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 E, E] → ℂ} (hφ : IsGL2TestFn (K1 𝔪) φ)
    {x : GL (Fin 2) 𝔸ᶠ[𝓞 E, E]}
    (hx : gl2Conv (K1 𝔪) (charProjTestFn 𝔪 ψ rep) φ x ≠ 0) :
    ∃ (s : 𝔸ᶠ[𝓞 E, E]ˣ) (y : GL (Fin 2) 𝔸ᶠ[𝓞 E, E]), x = scalarGL s * y ∧ φ y ≠ 0 := by
  have h1 : ∃ q : GL (Fin 2) 𝔸ᶠ[𝓞 E, E] ⧸ K1 𝔪,
      charProjTestFn 𝔪 ψ rep q.out * φ (q.out⁻¹ * x) ≠ 0 := by
    by_contra h; push Not at h
    exact hx (by simp only [gl2Conv]; simp_rw [h]; exact tsum_zero)
  obtain ⟨q, hq⟩ := h1
  have hq1 := left_ne_zero_of_mul hq
  have hq2 := right_ne_zero_of_mul hq
  have h2 : ∃ c : NarrowRayClassGroup 𝔪,
      q.out ∈ (fun u ↦ scalarGL (primeToIdele 𝔪 (rep c)) * u) '' (K1 𝔪 : Set _) := by
    by_contra h; push Not at h
    have h0 (c : NarrowRayClassGroup 𝔪) :
        (if q.out ∈ (fun u ↦ scalarGL (primeToIdele 𝔪 (rep c)) * u) '' (K1 𝔪 : Set _)
          then (1 : ℂ) else 0) = 0 := by
      split_ifs with hc
      · exact absurd hc (h c)
      · rfl
    exact hq1 (by simp only [charProjTestFn]; simp_rw [h0]; simp)
  obtain ⟨c, u, hu, huq⟩ := h2
  refine ⟨primeToIdele 𝔪 (rep c), u * (q.out⁻¹ * x), ?_, ?_⟩
  · have huq' : scalarGL (primeToIdele 𝔪 (rep c)) * u = q.out := huq
    rw [← mul_assoc, huq', mul_inv_cancel_left]
  · rw [hφ.1 u hu]; exact hq2

/-- If `v₀(tr δ) = -m` and `v₀(det δ) ≥ 2m + 1` then `tr(δ)² ≠ 4 det(δ)`. -/
theorem trace_sq_ne_four_det_of_valued {K : Type} [Field K] [NumberField K]
    (v₀ : HeightOneSpectrum (𝓞 K)) (δ : GL (Fin 2) K) (m : ℤ)
    (htr : Valued.v (algebraMap K (New.LocField v₀)
      (Matrix.trace (δ : Matrix (Fin 2) (Fin 2) K))) = WithZero.exp (-m))
    (hdet : 2 * m + 1 ≤ detOrdAt v₀ (diagEmb δ)) :
    (Matrix.trace (δ : Matrix (Fin 2) (Fin 2) K)) ^ 2 ≠ 4 * (δ.det : K) := by
  intro heq
  have hval := congrArg (fun x : K ↦ Valued.v (algebraMap K (New.LocField v₀) x)) heq
  simp only [map_pow, map_mul] at hval
  rw [htr] at hval
  have h2 : Valued.v (2 : New.LocField v₀) ≤ 1 := by
    rw [show (2 : New.LocField v₀) = 1 + 1 by norm_num]
    exact (Valuation.map_add_le_max' _ _ _).trans (by simp)
  have h4 : Valued.v (algebraMap K (New.LocField v₀) 4) ≤ 1 := by
    rw [map_ofNat, show (4 : New.LocField v₀) = 2 + 2 by norm_num]
    exact (Valuation.map_add_le_max' _ _ _).trans (max_le h2 h2)
  have hdet_eq : ((diagEmb δ).det : New.𝔸f K) v₀ = algebraMap K (New.LocField v₀) (δ.det : K) := by
    change (((algebraMap K (New.𝔸f K)).mapMatrix (δ : Matrix (Fin 2) (Fin 2) K)).det) v₀ = _
    rw [← RingHom.map_det]; rfl
  have hne : Valued.v (algebraMap K (New.LocField v₀) (δ.det : K)) ≠ 0 :=
    Valued.v.ne_zero_iff.mpr ((RingHom.injective (algebraMap K (New.LocField v₀))).ne δ.det.ne_zero)
  have hlog : WithZero.log (Valued.v (algebraMap K (New.LocField v₀) (δ.det : K))) ≤ -(2 * m + 1) := by
    rw [detOrdAt, adicOrd_def, hdet_eq] at hdet; omega
  have hlt : Valued.v (algebraMap K (New.LocField v₀) (δ.det : K)) < WithZero.exp (-m) ^ 2 := by
    rw [← WithZero.exp_log hne, sq, ← WithZero.exp_add]
    exact WithZero.exp_lt_exp.mpr (by omega)
  exact absurd hval (ne_of_gt (((mul_le_mul_of_nonneg_right h4 zero_le).trans_eq
    (one_mul _)).trans_lt hlt))

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

/-- `σ` moves the `w₂`-component of an adele to the `w₁`-component, preserving valuations. -/
theorem valued_quadSigmaAdele {d : ℕ} {w₁ w₂ : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (x : New.𝔸f (quadExtField F d)) :
    Valued.v (quadSigmaAdele F d x w₁) = Valued.v (x w₂) := by
  rw [quadSigmaAdele, New.adeleMap_apply _ hwσ]
  exact New.v_locMap_eq_of_surjective _ hwσ (quadExtGalAut F d).surjective _

theorem adicOrd_map_quadSigmaAdele {d : ℕ} {w₁ w₂ : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (s : (New.𝔸f (quadExtField F d))ˣ) :
    adicOrd (Units.map (quadSigmaAdele F d).toMonoidHom s) w₁ = adicOrd s w₂ := by
  rw [adicOrd_def, adicOrd_def]
  exact congrArg (fun t ↦ -WithZero.log t) (valued_quadSigmaAdele F hwσ (s : New.𝔸f _))

theorem detOrdAt_quadSigmaGL2Adele {d : ℕ} {w₁ w₂ : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (g : GL (Fin 2) (New.𝔸f (quadExtField F d))) :
    detOrdAt w₁ (quadSigmaGL2Adele F d g) = detOrdAt w₂ g := by
  rw [detOrdAt, detOrdAt, quadSigmaGL2Adele, Matrix.GeneralLinearGroup.map_det]
  exact adicOrd_map_quadSigmaAdele F hwσ g.det

theorem quadSigmaGL2Adele_scalarGL {d : ℕ} (s : (New.𝔸f (quadExtField F d))ˣ) :
    quadSigmaGL2Adele F d (scalarGL s) =
      scalarGL (Units.map (quadSigmaAdele F d).toMonoidHom s) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [quadSigmaGL2Adele, scalarGL]

theorem quadSigmaGL2Adele_diagEmb {d : ℕ} (γ : GL (Fin 2) (quadExtField F d)) :
    quadSigmaGL2Adele F d (diagEmb γ) = diagEmb (quadSigmaGL2 F d γ) := by
  ext i j
  simp [quadSigmaGL2Adele, quadSigmaAdele, diagEmb, quadSigmaGL2,
    Matrix.GeneralLinearGroup.map_apply]

/-- Local estimate at `w₁` for `x = s · y` with `y` satisfying the trace-unit conditions. -/
theorem twisted_scalar_mul_estimate {d : ℕ} {w₁ w₂ : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (s : (New.𝔸f (quadExtField F d))ˣ) (y : GL (Fin 2) (New.𝔸f (quadExtField F d)))
    (hdet : 2 ≤ detOrdAt w₁ y + detOrdAt w₂ y)
    (htr : Valued.v (((y * quadSigmaGL2Adele F d y : GL (Fin 2) (New.𝔸f (quadExtField F d))) :
        Matrix (Fin 2) (Fin 2) (New.𝔸f (quadExtField F d))) 0 0 w₁ +
      ((y * quadSigmaGL2Adele F d y : GL (Fin 2) (New.𝔸f (quadExtField F d))) :
        Matrix (Fin 2) (Fin 2) (New.𝔸f (quadExtField F d))) 1 1 w₁) = 1) :
    ∃ m : ℤ,
      Valued.v (((scalarGL s * y * quadSigmaGL2Adele F d (scalarGL s * y) :
          GL (Fin 2) (New.𝔸f (quadExtField F d))) :
          Matrix (Fin 2) (Fin 2) (New.𝔸f (quadExtField F d))) 0 0 w₁ +
        ((scalarGL s * y * quadSigmaGL2Adele F d (scalarGL s * y) :
          GL (Fin 2) (New.𝔸f (quadExtField F d))) :
          Matrix (Fin 2) (Fin 2) (New.𝔸f (quadExtField F d))) 1 1 w₁) = WithZero.exp (-m) ∧
      2 * m + 2 ≤ detOrdAt w₁ (scalarGL s * y * quadSigmaGL2Adele F d (scalarGL s * y)) := by
  set σs := Units.map (quadSigmaAdele F d).toMonoidHom s with hσs
  have hcomm : ∀ g : GL (Fin 2) (New.𝔸f (quadExtField F d)), g * scalarGL σs = scalarGL σs * g :=
    fun g ↦ by ext i j; simp [scalarGL, Matrix.GeneralLinearGroup.coe_scalar, mul_comm]
  have hprod : scalarGL s * y * quadSigmaGL2Adele F d (scalarGL s * y) =
      scalarGL (s * σs) * (y * quadSigmaGL2Adele F d y) := by
    rw [map_mul, quadSigmaGL2Adele_scalarGL, ← hσs, map_mul, mul_assoc (scalarGL s) y,
      ← mul_assoc y, hcomm y]
    group
  have hentry (M : GL (Fin 2) (New.𝔸f (quadExtField F d))) (i : Fin 2) :
      ((scalarGL (s * σs) * M : GL (Fin 2) (New.𝔸f (quadExtField F d))) :
        Matrix (Fin 2) (Fin 2) (New.𝔸f (quadExtField F d))) i i =
        ((s * σs : (New.𝔸f (quadExtField F d))ˣ) : New.𝔸f (quadExtField F d)) * M.1 i i := by
    fin_cases i <;>
      simp [scalarGL, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_apply, Fin.sum_univ_two]
  have hval : Valued.v (((s * σs : (New.𝔸f (quadExtField F d))ˣ) : New.𝔸f (quadExtField F d)) w₁) =
      WithZero.exp (-(adicOrd s w₁ + adicOrd s w₂)) := by
    rw [← adicOrd_map_quadSigmaAdele F hwσ s, ← hσs, ← adicOrd_mul, adicOrd_def, neg_neg,
      WithZero.exp_log (valued_coe_units_apply_ne_zero _ _)]
  refine ⟨adicOrd s w₁ + adicOrd s w₂, ?_, ?_⟩
  · rw [hprod, hentry, hentry, FiniteAdeleRing.mul_apply, FiniteAdeleRing.mul_apply, ← mul_add,
      map_mul, htr, mul_one, hval]
  · rw [detOrdAt_mul, detOrdAt_quadSigmaGL2Adele F hwσ, detOrdAt_mul, detOrdAt_mul,
      detOrdAt_scalar, detOrdAt_scalar]
    omega

/-- **Vanishing criterion.** If `x · σ(x)` is conjugate to the diagonal image of a global `δ` with
`tr(δ)² = 4 det(δ)`, then `e_ψ ⋆ φ₀` vanishes at `x`. -/
theorem charProj_conv_eq_zero_of_norm_conj {d : ℕ} (𝔫 : (Ideal (𝓞 F))⁰)
    (ψ : NarrowRayClassGroup (quadExtLevel F d 𝔫) →* ℂˣ)
    (rep : NarrowRayClassGroup (quadExtLevel F d 𝔫) →
      idealsPrimeTo (narrowRayModulus (quadExtLevel F d 𝔫)))
    {w₁ w₂ : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    {φ₀ : GL (Fin 2) (New.𝔸f (quadExtField F d)) → ℂ}
    (hφ₀ : IsGL2TestFn (K1 (quadExtLevel F d 𝔫)) φ₀)
    (htr₀ : ∀ g : GL (Fin 2) (New.𝔸f (quadExtField F d)), φ₀ g ≠ 0 →
      2 ≤ detOrdAt w₁ g + detOrdAt w₂ g ∧
      Valued.v (((g * quadSigmaGL2Adele F d g : GL (Fin 2) (New.𝔸f (quadExtField F d))) :
        Matrix (Fin 2) (Fin 2) (New.𝔸f (quadExtField F d))) 0 0 w₁ +
      ((g * quadSigmaGL2Adele F d g : GL (Fin 2) (New.𝔸f (quadExtField F d))) :
        Matrix (Fin 2) (Fin 2) (New.𝔸f (quadExtField F d))) 1 1 w₁) = 1)
    {x h : GL (Fin 2) (New.𝔸f (quadExtField F d))} {δ : GL (Fin 2) (quadExtField F d)}
    (hx : x * quadSigmaGL2Adele F d x = h⁻¹ * diagEmb δ * h)
    (hδ : (Matrix.trace (δ : Matrix (Fin 2) (Fin 2) (quadExtField F d))) ^ 2 =
      4 * (δ.det : quadExtField F d)) :
    gl2Conv (K1 (quadExtLevel F d 𝔫)) (charProjTestFn (quadExtLevel F d 𝔫) ψ rep) φ₀ x = 0 := by
  by_contra hne
  obtain ⟨s, y, rfl, hy⟩ := exists_scalar_mul_of_charProj_conv_ne_zero ψ rep hφ₀ hne
  obtain ⟨hdet, htr⟩ := htr₀ y hy
  obtain ⟨m, hT, hD⟩ := twisted_scalar_mul_estimate F hwσ s y hdet htr
  rw [hx] at hT hD
  have htr_eq : ((h⁻¹ * diagEmb δ * h : GL (Fin 2) (New.𝔸f (quadExtField F d))) :
        Matrix (Fin 2) (Fin 2) (New.𝔸f (quadExtField F d))) 0 0 w₁ +
      ((h⁻¹ * diagEmb δ * h : GL (Fin 2) (New.𝔸f (quadExtField F d))) :
        Matrix (Fin 2) (Fin 2) (New.𝔸f (quadExtField F d))) 1 1 w₁ =
      algebraMap (quadExtField F d) (New.LocField w₁)
        (Matrix.trace (δ : Matrix (Fin 2) (Fin 2) (quadExtField F d))) := by
    have hconj_tr : Matrix.trace ((h⁻¹ * diagEmb δ * h : GL (Fin 2) (New.𝔸f (quadExtField F d))) :
          Matrix (Fin 2) (Fin 2) (New.𝔸f (quadExtField F d))) =
        Matrix.trace ((diagEmb δ : GL (Fin 2) (New.𝔸f (quadExtField F d))) :
          Matrix (Fin 2) (Fin 2) (New.𝔸f (quadExtField F d))) := by
      change Matrix.trace (h.inv * (diagEmb δ).1 * h.1) = Matrix.trace (diagEmb δ).1
      rw [Matrix.trace_mul_comm (h.inv * (diagEmb δ).1) h.1, ← mul_assoc, h.val_inv, one_mul]
    rw [show ((h⁻¹ * diagEmb δ * h : GL (Fin 2) (New.𝔸f (quadExtField F d))) :
          Matrix (Fin 2) (Fin 2) (New.𝔸f (quadExtField F d))) 0 0 w₁ +
        ((h⁻¹ * diagEmb δ * h : GL (Fin 2) (New.𝔸f (quadExtField F d))) :
          Matrix (Fin 2) (Fin 2) (New.𝔸f (quadExtField F d))) 1 1 w₁ =
        (Matrix.trace ((h⁻¹ * diagEmb δ * h : GL (Fin 2) (New.𝔸f (quadExtField F d))) :
          Matrix (Fin 2) (Fin 2) (New.𝔸f (quadExtField F d)))) w₁ by
      simp [Matrix.trace, Fin.sum_univ_two], hconj_tr]
    simp only [Matrix.trace, Fin.sum_univ_two, FiniteAdeleRing.add_apply, map_add]; rfl
  rw [htr_eq] at hT
  rw [detOrdAt_conj] at hD
  exact trace_sq_ne_four_det_of_valued w₁ δ m hT (by omega) hδ

/-- **Twisted central and parabolic classes do not meet the support of `e_ψ ⋆ φ₀`**, in both
conventions `q⁻¹ γ σ(q)` and `σ(q)⁻¹ γ q`. -/
theorem charProj_conv_twisted_eq_zero {d : ℕ}
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d) (𝔫 : (Ideal (𝓞 F))⁰)
    (ψ : NarrowRayClassGroup (quadExtLevel F d 𝔫) →* ℂˣ)
    (rep : NarrowRayClassGroup (quadExtLevel F d 𝔫) →
      idealsPrimeTo (narrowRayModulus (quadExtLevel F d 𝔫)))
    {w₁ w₂ : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    {φ₀ : GL (Fin 2) (New.𝔸f (quadExtField F d)) → ℂ}
    (hφ₀ : IsGL2TestFn (K1 (quadExtLevel F d 𝔫)) φ₀)
    (htr₀ : ∀ g : GL (Fin 2) (New.𝔸f (quadExtField F d)), φ₀ g ≠ 0 →
      2 ≤ detOrdAt w₁ g + detOrdAt w₂ g ∧
      Valued.v (((g * quadSigmaGL2Adele F d g : GL (Fin 2) (New.𝔸f (quadExtField F d))) :
        Matrix (Fin 2) (Fin 2) (New.𝔸f (quadExtField F d))) 0 0 w₁ +
      ((g * quadSigmaGL2Adele F d g : GL (Fin 2) (New.𝔸f (quadExtField F d))) :
        Matrix (Fin 2) (Fin 2) (New.𝔸f (quadExtField F d))) 1 1 w₁) = 1)
    {γ : GL (Fin 2) (quadExtField F d)}
    (hγ : IsQuadTwistedCentral F d γ ∨ IsQuadTwistedParabolic F d γ)
    (q : GL (Fin 2) (New.𝔸f (quadExtField F d))) :
    gl2Conv (K1 (quadExtLevel F d 𝔫)) (charProjTestFn (quadExtLevel F d 𝔫) ψ rep) φ₀
        (q⁻¹ * diagEmb γ * quadSigmaGL2Adele F d q) = 0 ∧
      gl2Conv (K1 (quadExtLevel F d 𝔫)) (charProjTestFn (quadExtLevel F d 𝔫) ψ rep) φ₀
        ((quadSigmaGL2Adele F d q)⁻¹ * diagEmb γ * q) = 0 := by
  have hδ : (Matrix.trace (quadTwistedNormGL2 F d γ :
      Matrix (Fin 2) (Fin 2) (quadExtField F d))) ^ 2 =
        4 * ((quadTwistedNormGL2 F d γ).det : quadExtField F d) := by
    rcases hγ with ⟨c, hc⟩ | ⟨h, -⟩
    · rw [Matrix.GeneralLinearGroup.val_det_apply, hc]
      simp [Matrix.trace, Matrix.GeneralLinearGroup.coe_scalar]; ring
    · exact h
  have hinv := quadSigmaGL2Adele_involutive F hσ q
  refine ⟨charProj_conv_eq_zero_of_norm_conj F 𝔫 ψ rep hwσ hφ₀ htr₀ (h := q)
      (δ := quadTwistedNormGL2 F d γ) ?_ hδ,
    charProj_conv_eq_zero_of_norm_conj F 𝔫 ψ rep hwσ hφ₀ htr₀ (h := quadSigmaGL2Adele F d q)
      (δ := quadTwistedNormGL2 F d γ) ?_ hδ⟩
  · simp only [map_mul, map_inv, hinv, quadSigmaGL2Adele_diagEmb, quadTwistedNormGL2]
    group
  · simp only [map_mul, map_inv, hinv, quadSigmaGL2Adele_diagEmb, quadTwistedNormGL2]
    group

end Lib.HilbertGalois
