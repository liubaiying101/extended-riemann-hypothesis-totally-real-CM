module

public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.Voronoi.DetUnit
public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.Voronoi.LeadingTerm
public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.Voronoi.Voronoi
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

/-!
# Gluing Voronoi Lattice Geometry, Determinant Units, and Formal `q`-Series Leading Terms

Instantiates the abstract Voronoi cell generation (`Voronoi`), `p`-unit determinant extraction
(`DetUnit`), and trace-ordered leading-term determinant machinery (`LeadingTerm`) to a totally
real number field `F` with the trace bilinear form `traceForm e (x, y) = Tr_{F/ℚ}(e x y)`:

1. **Trace bilinear form & Voronoi spanning**: `traceForm`, `traceForm_symm`, `traceForm_pos`,
   `exists_nat_mul_traceForm_int_of_le_fractionalIdeal`, `span_voronoiSet_traceForm_of_le`, and
   `span_voronoiSet_traceForm` (`Submodule.span ℤ (voronoiSet 𝓞_F Λ' (traceForm e) N) = Λ'` for
   `3 ≤ N` and `𝓞_F ≤ Λ'`).
2. **Support / leading-term bridge**: `leadAt_of_voronoiSet` and
   `leadAt_of_voronoiSet_ringOfIntegers`: any `FormalQSeries` supported on shifted quadratic
   exponents `κ • e * (N⁻¹ • c + x)^2` (`x ∈ Λ`) with `c ∈ voronoiSet` leads at
   `ν = κ • e * (N⁻¹ • c)^2`.
3. **Combined nonvanishing mod `J` (and mod `p`)**: `coeff_det_of_voronoiSet_row_units`,
   `exists_coeff_det_not_mem_span`, `exists_coeff_det_not_mem_of_intMatrix`, and
   `exists_coeff_det_not_mem_of_pairingMatrix`.
-/

@[expose] public section

noncomputable section

open Matrix NumberField Ideal
open Lib.HilbertModularForms.Geometry.Compactification
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Compactification.TateScheme

variable {F : Type} [Field F] [NumberField F]

section TraceForm

/-- The rational trace bilinear form `(x, y) ↦ Tr_{F/ℚ}(e * x * y)` on `F`. -/
def traceForm (e : F) : F →ₗ[ℚ] F →ₗ[ℚ] ℚ where
  toFun x := (Algebra.trace ℚ F).comp (LinearMap.mulLeft ℚ (e * x))
  map_add' x y := by
    ext z
    simp [mul_add, add_mul, mul_assoc, map_add]
  map_smul' q x := by
    ext z
    simp [mul_assoc, map_smul]

@[simp]
theorem traceForm_apply (e x y : F) : traceForm e x y = Algebra.trace ℚ F (e * x * y) :=
  rfl

theorem traceForm_symm (e x y : F) : traceForm e x y = traceForm e y x := by
  simp only [traceForm_apply]
  congr 1
  ring

/-- For a totally positive `e : F` in a totally real number field, `traceForm e` is positive
definite. -/
theorem traceForm_pos [NumberField.IsTotallyReal F] {e : F}
    (he : NumberField.IsTotallyPositive e) (x : F) (hx : x ≠ 0) :
    0 < traceForm e x x := by
  rw [traceForm_apply]
  refine trace_pos_of_isTotallyPositive (NumberField.isTotallyPositive_iff.mpr fun w hw ↦ ?_)
  rw [map_mul, map_mul, mul_assoc, ← sq]
  refine mul_pos (NumberField.isTotallyPositive_iff.mp he w hw) ?_
  exact sq_pos_of_ne_zero ((map_ne_zero_iff _ (RingHom.injective _)).mpr hx)

omit [NumberField F] in
/-- Membership in `((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ`
is equivalent to being in the image of `𝓞 F → F`. -/
theorem mem_one_fractionalIdeal_restrictScalars_iff (x : F) :
    x ∈ ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ ↔
      ∃ a : 𝓞 F, (a : F) = x := by
  simp only [Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
    FractionalIdeal.mem_one_iff]

private lemma exists_pos_nat_mul_eq_mul_of_mem_nonZeroDivisors {d : 𝓞 F} (hd : d ∈ (𝓞 F)⁰) :
    ∃ (D : ℕ) (c : 𝓞 F), 0 < D ∧ (D : 𝓞 F) = d * c := by
  let I : Ideal (𝓞 F) := Ideal.span {d}
  have hI : I ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact nonZeroDivisors.ne_zero hd
  have hDpos : 0 < Ideal.absNorm I :=
    Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hI)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (Ideal.absNorm_mem I)
  exact ⟨Ideal.absNorm I, c, hDpos, hc⟩

/-- Integrality/discreteness of `traceForm e` on any `ℤ`-submodule `Λ'` bounded above by a
fractional ideal `M`: there is a positive natural number `D` such that `D * traceForm e w w ∈ ℤ`
for all `w ∈ Λ'`. -/
theorem exists_nat_mul_traceForm_int_of_le_fractionalIdeal (e : F)
    (M : FractionalIdeal (𝓞 F)⁰ F) {Λ' : Submodule ℤ F}
    (hΛ' : Λ' ≤ (M : Submodule (𝓞 F) F).restrictScalars ℤ) :
    ∃ D : ℕ, 0 < D ∧ ∀ w ∈ Λ', ∃ k : ℤ, (D : ℚ) * traceForm e w w = k := by
  obtain ⟨⟨a_e, ⟨d_e, hd_e⟩⟩, he_eq⟩ := IsLocalization.surj (𝓞 F)⁰ e
  obtain ⟨D₁, c₁, hD₁, hD₁_eq⟩ := exists_pos_nat_mul_eq_mul_of_mem_nonZeroDivisors hd_e
  obtain ⟨d_M, hd_M, hdM_mem⟩ := M.2
  obtain ⟨D₂, c₂, hD₂, hD₂_eq⟩ := exists_pos_nat_mul_eq_mul_of_mem_nonZeroDivisors hd_M
  refine ⟨D₁ * D₂ * D₂, mul_pos (mul_pos hD₁ hD₂) hD₂, fun w hw ↦ ?_⟩
  obtain ⟨a_w, haw⟩ := hdM_mem w (hΛ' hw)
  have hD₁e : (D₁ : F) * e = ((c₁ * a_e : 𝓞 F) : F) := by
    have hD₁F : (D₁ : F) = (d_e : F) * (c₁ : F) := by
      have := congrArg (algebraMap (𝓞 F) F) hD₁_eq
      simpa using this
    have heF : e * (d_e : F) = (a_e : F) := he_eq
    calc (D₁ : F) * e = (c₁ : F) * (e * (d_e : F)) := by rw [hD₁F]; ring
      _ = (c₁ : F) * (a_e : F) := by rw [heF]
      _ = ((c₁ * a_e : 𝓞 F) : F) := by simp
  have hD₂w : (D₂ : F) * w = ((c₂ * a_w : 𝓞 F) : F) := by
    have hD₂F : (D₂ : F) = (d_M : F) * (c₂ : F) := by
      have := congrArg (algebraMap (𝓞 F) F) hD₂_eq
      simpa using this
    have hwF : (d_M : F) * w = (a_w : F) := by
      rw [← Algebra.smul_def, ← haw]
    calc (D₂ : F) * w = (c₂ : F) * ((d_M : F) * w) := by rw [hD₂F]; ring
      _ = (c₂ : F) * (a_w : F) := by rw [hwF]
      _ = ((c₂ * a_w : 𝓞 F) : F) := by simp
  let α : 𝓞 F := (c₁ * a_e) * (c₂ * a_w) * (c₂ * a_w)
  have hprod : (((D₁ * D₂ * D₂ : ℕ) : ℚ) • (e * w * w)) = (α : F) := by
    rw [Algebra.smul_def, map_natCast]
    push_cast [α]
    calc (D₁ : F) * (D₂ : F) * (D₂ : F) * (e * w * w)
        = ((D₁ : F) * e) * ((D₂ : F) * w) * ((D₂ : F) * w) := by ring
      _ = ((c₁ * a_e : 𝓞 F) : F) * ((c₂ * a_w : 𝓞 F) : F) * ((c₂ * a_w : 𝓞 F) : F) := by
            rw [hD₁e, hD₂w]
      _ = (c₁ : F) * (a_e : F) * ((c₂ : F) * (a_w : F)) * ((c₂ : F) * (a_w : F)) := by simp
  have hint : IsIntegral ℤ (Algebra.trace ℚ F (((D₁ * D₂ * D₂ : ℕ) : ℚ) • (e * w * w))) := by
    rw [hprod]
    exact Algebra.isIntegral_trace (NumberField.RingOfIntegers.isIntegral_coe α)
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  refine ⟨k, ?_⟩
  rw [traceForm_apply, ← smul_eq_mul, ← map_smul]
  simpa using hk.symm

/-- General Voronoi spanning corollary for `traceForm e` on any `Λ ≤ Λ' ≤ M` (`M` a fractional
ideal) with `2 < N`. -/
theorem span_voronoiSet_traceForm_of_le [NumberField.IsTotallyReal F] {e : F}
    (he : NumberField.IsTotallyPositive e) (M : FractionalIdeal (𝓞 F)⁰ F)
    {Λ Λ' : Submodule ℤ F} (hΛ : Λ ≤ Λ')
    (hΛ' : Λ' ≤ (M : Submodule (𝓞 F) F).restrictScalars ℤ) {N : ℚ} (hN : 2 < N) :
    Submodule.span ℤ (voronoiSet Λ Λ' (traceForm e) N) = Λ' := by
  obtain ⟨D, hD, hDk⟩ := exists_nat_mul_traceForm_int_of_le_fractionalIdeal e M hΛ'
  exact span_voronoiSet hΛ (traceForm_symm e) (traceForm_pos he)
    ⟨(D : ℚ), by exact_mod_cast hD, hDk⟩ hN

/-- **P5e-1 (`span_voronoiSet_traceForm`).** For totally positive `e : F`, a fractional ideal `Λ'`
containing `𝓞_F`, and `3 ≤ N`, the Voronoi set of `𝓞_F` inside `Λ'` for `traceForm e` spans `Λ'`
over `ℤ`. -/
theorem span_voronoiSet_traceForm [NumberField.IsTotallyReal F] {e : F}
    (he : NumberField.IsTotallyPositive e) (Λ' : FractionalIdeal (𝓞 F)⁰ F)
    (h1 : ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ ≤
      (Λ' : Submodule (𝓞 F) F).restrictScalars ℤ)
    {N : ℚ} (hN : 3 ≤ N) :
    Submodule.span ℤ
      (voronoiSet
        (((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ)
        ((Λ' : Submodule (𝓞 F) F).restrictScalars ℤ)
        (traceForm e) N) =
      (Λ' : Submodule (𝓞 F) F).restrictScalars ℤ :=
  span_voronoiSet_traceForm_of_le he Λ' h1 le_rfl (by linarith)

end TraceForm

section LeadingTermBridge

variable [NumberField.IsTotallyReal F]

/-- **P5e-2 (support / leading-term bridge, general lattice `Λ`).** If `f : FormalQSeries F M R`
is supported on exponents `κ • e * (N⁻¹ • c + x)^2` for `x ∈ Λ`, with `c ∈ voronoiSet Λ Λ'
(traceForm e) N` and `0 < κ`, then `f` has leading term at `ν` where `ν.1 = κ • e * (N⁻¹ • c)^2`. -/
theorem leadAt_of_voronoiSet {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {R : Type*} [CommRing R]
    {Λ Λ' : Submodule ℤ F} {e : F} (he : NumberField.IsTotallyPositive e)
    {κ : ℚ} (hκ : 0 < κ) {N : ℚ} {c : F} (hc : c ∈ voronoiSet Λ Λ' (traceForm e) N)
    {f : FormalQSeries F M R} {ν : PosSupport M}
    (hν : ν.1 = κ • e * (N⁻¹ • c) ^ 2)
    (hsupp : ∀ μ : PosSupport M, f.coeff μ ≠ 0 → ∃ x ∈ Λ, μ.1 = κ • e * (N⁻¹ • c + x) ^ 2) :
    LeadAt f ν := by
  have htr_formula (y : F) : Algebra.trace ℚ F (κ • e * y ^ 2) = κ * traceForm e y y := by
    rw [sq, smul_mul_assoc, ← mul_assoc, map_smul, smul_eq_mul, traceForm_apply]
  intro μ hμ
  obtain ⟨x, hxΛ, hμ_eq⟩ := hsupp μ hμ
  by_cases hx0 : x = 0
  · have hμν : μ = ν := Subtype.ext (by rw [hμ_eq, hx0, add_zero, hν])
    subst hμν
    exact ⟨le_rfl, fun _ ↦ rfl⟩
  · have hlt_form : traceForm e (N⁻¹ • c) (N⁻¹ • c) <
        traceForm e (N⁻¹ • c + x) (N⁻¹ • c + x) :=
      unique_min_of_mem_voronoiSet (traceForm_symm e) (traceForm_pos he) hc x hxΛ hx0
    have hlt_tr : tr ν < tr μ := by
      change Algebra.trace ℚ F ν.1 < Algebra.trace ℚ F μ.1
      rw [hν, hμ_eq, htr_formula, htr_formula]
      exact mul_lt_mul_of_pos_left hlt_form hκ
    exact ⟨hlt_tr.le, fun heq ↦ absurd heq hlt_tr.ne'⟩

/-- **P5e-2 (`𝓞_F` specialization).** Same as `leadAt_of_voronoiSet` for
`Λ = ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ`, taking shifts
`x : 𝓞 F`. -/
theorem leadAt_of_voronoiSet_ringOfIntegers {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {R : Type*}
    [CommRing R] {Λ' : Submodule ℤ F} {e : F} (he : NumberField.IsTotallyPositive e)
    {κ : ℚ} (hκ : 0 < κ) {N : ℚ} {c : F}
    (hc : c ∈ voronoiSet
      (((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ) Λ'
      (traceForm e) N)
    {f : FormalQSeries F M R} {ν : PosSupport M}
    (hν : ν.1 = κ • e * (N⁻¹ • c) ^ 2)
    (hsupp : ∀ μ : PosSupport M, f.coeff μ ≠ 0 →
      ∃ x : 𝓞 F, μ.1 = κ • e * (N⁻¹ • c + (x : F)) ^ 2) :
    LeadAt f ν :=
  leadAt_of_voronoiSet he hκ hc hν fun μ hμ ↦ by
    obtain ⟨x, hx⟩ := hsupp μ hμ
    exact ⟨(x : F), (mem_one_fractionalIdeal_restrictScalars_iff (x : F)).mpr ⟨x, rfl⟩, hx⟩

end LeadingTermBridge

section CombinedDet

variable [NumberField.IsTotallyReal F]

/-- Leading coefficient formula for a matrix whose `i`-th row is supported on the `c i`-coset
(`c i ∈ voronoiSet`) and has leading coefficients `u i * C i k`. -/
theorem coeff_det_of_voronoiSet_row_units {g : ℕ} {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {R : Type*} [CommRing R] {Λ Λ' : Submodule ℤ F} {e : F}
    (he : NumberField.IsTotallyPositive e) {κ : ℚ} (hκ : 0 < κ) {N : ℚ}
    (A : Matrix (Fin g) (Fin g) (FormalQSeries F M R))
    (c : Fin g → F) (hc : ∀ i, c i ∈ voronoiSet Λ Λ' (traceForm e) N)
    (ν : Fin g → PosSupport M) (hν : ∀ i, (ν i).1 = κ • e * (N⁻¹ • c i) ^ 2)
    (hsupp : ∀ i k (μ : PosSupport M), (A i k).coeff μ ≠ 0 →
      ∃ x ∈ Λ, μ.1 = κ • e * (N⁻¹ • c i + x) ^ 2)
    (u : Fin g → R) (C : Matrix (Fin g) (Fin g) R)
    (hlead : ∀ i k, (A i k).coeff (ν i) = u i * C i k) :
    (A.det).coeff (PosSupport.sum ν) = (∏ i, u i) * C.det := by
  have hLead : ∀ i k, LeadAt (A i k) (ν i) := fun i k ↦
    leadAt_of_voronoiSet he hκ (hc i) (hν i) (hsupp i k)
  rw [coeff_det_of_leadAt A ν hLead]
  have hmat : Matrix.of (fun i k ↦ (A i k).coeff (ν i)) = Matrix.diagonal u * C := by
    ext i k
    simp [hlead]
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal]

/-- **P5e-3 (`exists_coeff_det_not_mem_span`).** If row `i` of `A` is supported on the `c i`-coset
with `c i ∈ voronoiSet`, has leading coefficients `(A i k).coeff (ν i) = u i * C i k` with each
`u i` a unit in `R`, and `C.det ∉ J`, then some Fourier coefficient of `A.det` lies outside `J`. -/
theorem exists_coeff_det_not_mem_span {g : ℕ} {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {R : Type*} [CommRing R] {Λ Λ' : Submodule ℤ F} {e : F}
    (he : NumberField.IsTotallyPositive e) {κ : ℚ} (hκ : 0 < κ) {N : ℚ}
    (A : Matrix (Fin g) (Fin g) (FormalQSeries F M R))
    (c : Fin g → F) (hc : ∀ i, c i ∈ voronoiSet Λ Λ' (traceForm e) N)
    (ν : Fin g → PosSupport M) (hν : ∀ i, (ν i).1 = κ • e * (N⁻¹ • c i) ^ 2)
    (hsupp : ∀ i k (μ : PosSupport M), (A i k).coeff μ ≠ 0 →
      ∃ x ∈ Λ, μ.1 = κ • e * (N⁻¹ • c i + x) ^ 2)
    (u : Fin g → R) (hu : ∀ i, IsUnit (u i)) (C : Matrix (Fin g) (Fin g) R)
    (hlead : ∀ i k, (A i k).coeff (ν i) = u i * C i k)
    {J : Ideal R} (hC : C.det ∉ J) :
    ∃ μ : PosSupport M, (A.det).coeff μ ∉ J := by
  have hLead : ∀ i k, LeadAt (A i k) (ν i) := fun i k ↦
    leadAt_of_voronoiSet he hκ (hc i) (hν i) (hsupp i k)
  refine not_mem_of_coeff_det A ν hLead ?_
  have hmat : Matrix.of (fun i k ↦ (A i k).coeff (ν i)) = Matrix.diagonal u * C := by
    ext i k
    simp [hlead]
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal]
  have hprod_unit : IsUnit (∏ i : Fin g, u i) :=
    Finset.prod_induction u IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one fun i _ ↦ hu i
  rwa [Ideal.unit_mul_mem_iff_mem J hprod_unit]

/-- **P5e-3 (`ℤ`-matrix version).** When `C = C_int.map (Int.castRingHom R)` for an integer matrix
`C_int`, `∀ z : ℤ, (z : R) ∈ J → (p : ℤ) ∣ z`, and `¬ (p : ℤ) ∣ C_int.det`, some Fourier
coefficient of `A.det` lies outside `J`. -/
theorem exists_coeff_det_not_mem_of_intMatrix {g : ℕ} {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {R : Type*} [CommRing R] {Λ Λ' : Submodule ℤ F} {e : F}
    (he : NumberField.IsTotallyPositive e) {κ : ℚ} (hκ : 0 < κ) {N : ℚ}
    (A : Matrix (Fin g) (Fin g) (FormalQSeries F M R))
    (c : Fin g → F) (hc : ∀ i, c i ∈ voronoiSet Λ Λ' (traceForm e) N)
    (ν : Fin g → PosSupport M) (hν : ∀ i, (ν i).1 = κ • e * (N⁻¹ • c i) ^ 2)
    (hsupp : ∀ i k (μ : PosSupport M), (A i k).coeff μ ≠ 0 →
      ∃ x ∈ Λ, μ.1 = κ • e * (N⁻¹ • c i + x) ^ 2)
    (u : Fin g → R) (hu : ∀ i, IsUnit (u i)) (C_int : Matrix (Fin g) (Fin g) ℤ)
    (hlead : ∀ i k, (A i k).coeff (ν i) = u i * (C_int.map (Int.castRingHom R)) i k)
    {J : Ideal R} {p : ℕ} (hJ : ∀ z : ℤ, (z : R) ∈ J → (p : ℤ) ∣ z)
    (hdet : ¬ (p : ℤ) ∣ C_int.det) :
    ∃ μ : PosSupport M, (A.det).coeff μ ∉ J := by
  refine exists_coeff_det_not_mem_span he hκ A c hc ν hν hsupp u hu
    (C_int.map (Int.castRingHom R)) hlead ?_
  intro hmem
  have hmap_det : (C_int.map (Int.castRingHom R)).det = (C_int.det : R) :=
    (RingHom.map_det (Int.castRingHom R) C_int).symm
  rw [hmap_det] at hmem
  exact hdet (hJ C_int.det hmem)

/-- **P5e-3 (pairing-matrix specialization).** Directly plugs `pairingMatrix P c b''` (with unit
Gram determinant and `p ∤ (b.toMatrix c).det`) into `exists_coeff_det_not_mem_of_intMatrix`. -/
theorem exists_coeff_det_not_mem_of_pairingMatrix {g : ℕ} {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {R : Type*} [CommRing R] {Λ Λ' : Submodule ℤ F} {Λ'' : Type*} [AddCommGroup Λ''] {e : F}
    (he : NumberField.IsTotallyPositive e) {κ : ℚ} (hκ : 0 < κ) {N : ℚ}
    (P : Λ' →ₗ[ℤ] Λ'' →ₗ[ℤ] ℤ) (b : Module.Basis (Fin g) ℤ Λ') (b'' : Fin g → Λ'')
    (hG : IsUnit (pairingMatrix P b b'').det)
    (A : Matrix (Fin g) (Fin g) (FormalQSeries F M R))
    (c : Fin g → Λ') (hc : ∀ i, (c i : F) ∈ voronoiSet Λ Λ' (traceForm e) N)
    (ν : Fin g → PosSupport M) (hν : ∀ i, (ν i).1 = κ • e * (N⁻¹ • (c i : F)) ^ 2)
    (hsupp : ∀ i k (μ : PosSupport M), (A i k).coeff μ ≠ 0 →
      ∃ x ∈ Λ, μ.1 = κ • e * (N⁻¹ • (c i : F) + x) ^ 2)
    (u : Fin g → R) (hu : ∀ i, IsUnit (u i))
    (hlead : ∀ i k,
      (A i k).coeff (ν i) = u i * ((pairingMatrix P c b'').map (Int.castRingHom R)) i k)
    {J : Ideal R} {p : ℕ} (hJ : ∀ z : ℤ, (z : R) ∈ J → (p : ℤ) ∣ z)
    (hdet : ¬ (p : ℤ) ∣ (b.toMatrix c).det) :
    ∃ μ : PosSupport M, (A.det).coeff μ ∉ J :=
  exists_coeff_det_not_mem_of_intMatrix he hκ A (fun i ↦ (c i : F)) hc ν hν hsupp u hu
    (pairingMatrix P c b'') hlead hJ
    (not_dvd_det_pairingMatrix_of_isUnit_gram P b b'' c hG hdet)

end CombinedDet

end Lib.HilbertModularForms.Geometry.Compactification.TateScheme
