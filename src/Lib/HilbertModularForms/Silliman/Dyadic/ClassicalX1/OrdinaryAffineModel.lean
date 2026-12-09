module

public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.SpecialFiberHelpers
public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.XOneGenSpecialFiber
import Mathlib.Tactic.Lemma

/-!
# Ordinary Affine Model `A₀` and Supersingular Closed Point `x_ss` on `X₁(M')_k`

Constructs for `(O, ϖ, M')`:
- `X₀_kOf := (xOneGen_specialFiber O hM'4 hM').left`,
- `A₀Of := infinityChart O (xOneGenCoord O hM'4 hM')` (`IsDomain`, `IsNoetherianRing`,
  `IsIntegrallyClosed`, `FaithfulSMul O A₀Of`),
- open immersion `V₀_kOf : Spec (.of (A₀Of ⧸ (ϖ))) ⟶ X₀_kOf` and `isDomain_A₀Of_quot`,
- finite-chart special fiber `V_ssChartOf : Spec (.of B₀ChartOf) ⟶ X₀_kOf` and supersingular
  closed point `x₀_chart` over `(ϖ, j - 1728)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits IsLocalRing TauCeti TauCeti.AlgebraicGeometry
open projectiveLineNormalization

namespace Lib.HilbertModularForms.Geometry.Classical.X1

section FixedLevel

variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable [Algebra ℤ_[2] O] [CharZero O]
variable {M' : ℕ} [NeZero M'] (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O))
variable [IsDomain (yOneBaseRing O M')]

/-- Special fiber `X₁(M')_k` over `k = ResidueField O`. -/
abbrev X₀_kOf : Scheme.{0} := (xOneGen_specialFiber O hM'4 hM').left

/-- Ordinary + cusp affine model `A₀ = infinityChart O (xOneGenCoord O hM'4 hM')`. -/
def A₀Of : Type := infinityChart O (xOneGenCoord O hM'4 hM')

instance : CommRing (A₀Of O hM'4 hM') :=
  inferInstanceAs (CommRing (infinityChart O (xOneGenCoord O hM'4 hM')))

instance : IsDomain (A₀Of O hM'4 hM') :=
  inferInstanceAs (IsDomain (infinityChart O (xOneGenCoord O hM'4 hM')))

instance : Algebra O (A₀Of O hM'4 hM') :=
  inferInstanceAs (Algebra O (infinityChart O (xOneGenCoord O hM'4 hM')))

instance : Algebra (A₀Of O hM'4 hM') (xOneField O M') :=
  inferInstanceAs (Algebra (infinityChart O (xOneGenCoord O hM'4 hM')) (xOneField O M'))

/-- Canonical `O`-algebra equivalence `A₀Of ≃ₐ[O] infinityChart`. -/
def a₀OfEquivInfinityChart :
    A₀Of O hM'4 hM' ≃ₐ[O] infinityChart O (xOneGenCoord O hM'4 hM') :=
  AlgEquiv.refl

lemma isNoetherianRing_A₀Of : IsNoetherianRing (A₀Of O hM'4 hM') := by
  let u := xOneGenCoord O hM'4 hM'
  let Ainf := Algebra.adjoin O {((u⁻¹ : (xOneField O M')ˣ) : xOneField O M')}
  let einf := adjoinCoordInvGenEquivPoly O hM'4 hM'
  have _ : IsNoetherianRing Ainf := isNoetherianRing_of_ringEquiv (Polynomial O) einf.symm.toRingEquiv
  have _ : Module.Finite Ainf (infinityChart O u) := finite_xOneGenInfinityChart O hM'4 hM'
  have _ : IsNoetherianRing (infinityChart O u) :=
    Algebra.FiniteType.isNoetherianRing Ainf (infinityChart O u)
  exact isNoetherianRing_of_ringEquiv (infinityChart O u)
    (a₀OfEquivInfinityChart O hM'4 hM').symm.toRingEquiv

lemma isIntegrallyClosed_A₀Of : IsIntegrallyClosed (A₀Of O hM'4 hM') :=
  isIntegrallyClosed_xOneGenInfinityChart O hM'4 hM'

lemma isFractionRing_A₀Of : IsFractionRing (A₀Of O hM'4 hM') (xOneField O M') :=
  isFractionRing_xOneGenInfinityChart O hM'4 hM'

omit [IsDiscreteValuationRing O] in
lemma faithfulSMul_A₀Of : FaithfulSMul O (A₀Of O hM'4 hM') := by
  refine ⟨fun {r₁ r₂} h ↦ ?_⟩
  have hmap : algebraMap O (A₀Of O hM'4 hM') r₁ = algebraMap O (A₀Of O hM'4 hM') r₂ := by
    have h1 := h (1 : A₀Of O hM'4 hM')
    rwa [Algebra.smul_def, Algebra.smul_def, mul_one, mul_one] at h1
  let u := xOneGenCoord O hM'4 hM'
  let einf := adjoinCoordInvGenEquivPoly O hM'4 hM'
  have hr : algebraMap O (xOneField O M') r₁ = algebraMap O (xOneField O M') r₂ :=
    congrArg Subtype.val hmap
  have h1 : (algebraMap O (Algebra.adjoin O {((u⁻¹ : (xOneField O M')ˣ) : xOneField O M')})) r₁ =
      (algebraMap O (Algebra.adjoin O {((u⁻¹ : (xOneField O M')ˣ) : xOneField O M')})) r₂ :=
    Subtype.ext hr
  have h2 := congrArg einf h1
  rw [einf.commutes, einf.commutes] at h2
  exact Polynomial.C_injective h2

omit [IsDiscreteValuationRing O] in
lemma span_map_a₀Of (ϖ : O) :
    Ideal.map (a₀OfEquivInfinityChart O hM'4 hM').toRingHom
        (Ideal.span {algebraMap O (A₀Of O hM'4 hM') ϖ}) =
      Ideal.span {algebraMap O (infinityChart O (xOneGenCoord O hM'4 hM')) ϖ} := by
  rw [Ideal.map_span, Set.image_singleton]
  simp [(a₀OfEquivInfinityChart O hM'4 hM').commutes]

/-- Open immersion `Spec (.of (A₀ ⧸ (ϖ))) ⟶ X₀_k`. -/
def V₀_kOf {ϖ : O} (hϖ : Irreducible ϖ) :
    Spec (.of (A₀Of O hM'4 hM' ⧸ Ideal.span {algebraMap O (A₀Of O hM'4 hM') ϖ})) ⟶
      X₀_kOf O hM'4 hM' :=
  let u := xOneGenCoord O hM'4 hM'
  let e := quotEquivOfRingEquiv (a₀OfEquivInfinityChart O hM'4 hM').toRingEquiv
    (span_map_a₀Of O hM'4 hM' ϖ)
  (Scheme.Spec.mapIso e.symm.toCommRingCatIso.op).hom ≫
    specialFiberOpenImmersionOfChart O hϖ (ιInfinity O u) (ιInfinity_over O u)

lemma isOpenImmersion_V₀_kOf {ϖ : O} (hϖ : Irreducible ϖ) :
    IsOpenImmersion (V₀_kOf O hM'4 hM' hϖ) := by
  let u := xOneGenCoord O hM'4 hM'
  let _ : IsOpenImmersion (ιInfinity O u) := isOpenImmersion_ιInfinity_gen O u
  have _ : IsOpenImmersion (specialFiberOpenImmersionOfChart O hϖ (ιInfinity O u)
      (ιInfinity_over O u)) :=
    isOpenImmersion_specialFiberOpenImmersionOfChart O hϖ (ιInfinity O u) (ιInfinity_over O u)
  dsimp only [V₀_kOf]
  exact IsOpenImmersion.comp _ _

private lemma not_isUnit_ϖ_infinityChart {ϖ : O} (hϖ : Irreducible ϖ) :
    ¬ IsUnit (algebraMap O (A₀Of O hM'4 hM') ϖ) := by
  intro hunit
  let u := xOneGenCoord O hM'4 hM'
  let e := a₀OfEquivInfinityChart O hM'4 hM'
  have hunit' : IsUnit (algebraMap O (infinityChart O u) ϖ) := by
    have h := hunit.map e.toRingHom
    change IsUnit (e (algebraMap O (A₀Of O hM'4 hM') ϖ)) at h
    rwa [e.commutes] at h
  exact not_isUnit_ϖ_infGen O u hϖ (adjoinCoordInvGenEquivPoly O hM'4 hM')
    (finite_xOneGenInfinityChart O hM'4 hM') hunit'

lemma isDomain_A₀Of_quot [IsAdicComplete (maximalIdeal O) O]
    (hM'5 : 5 ≤ M') {ϖ : O} (hϖ : Irreducible ϖ) :
    IsDomain (A₀Of O hM'4 hM' ⧸ Ideal.span {algebraMap O (A₀Of O hM'4 hM') ϖ}) := by
  let A₀_k := A₀Of O hM'4 hM' ⧸ Ideal.span {algebraMap O (A₀Of O hM'4 hM') ϖ}
  have htop : Ideal.span {algebraMap O (A₀Of O hM'4 hM') ϖ} ≠ ⊤ := by
    rw [Ideal.ne_top_iff_one, Ideal.mem_span_singleton]
    rintro ⟨a, ha⟩
    exact not_isUnit_ϖ_infinityChart O hM'4 hM' hϖ (isUnit_iff_exists_inv.mpr ⟨a, ha.symm⟩)
  have _ : Nontrivial A₀_k := Ideal.Quotient.nontrivial_iff.mpr htop
  have _ : AlgebraicGeometry.IsIntegral (X₀_kOf O hM'4 hM') :=
    isIntegral_xOneGen_specialFiber O hM'4 hM' hM'5
  have _ : IsOpenImmersion (V₀_kOf O hM'4 hM' hϖ) := isOpenImmersion_V₀_kOf O hM'4 hM' hϖ
  have _ : Nonempty (Spec (.of A₀_k)) := inferInstance
  have _ : AlgebraicGeometry.IsIntegral (Spec (.of A₀_k)) :=
    isIntegral_of_isOpenImmersion (V₀_kOf O hM'4 hM' hϖ)
  let e := (Scheme.ΓSpecIso (.of A₀_k)).commRingCatIsoToRingEquiv
  exact e.symm.injective.isDomain e.symm.toRingHom

/-- Finite chart special fiber ring `B₀_chart = finiteChart O u ⧸ (ϖ)` around `j = 1728`. -/
abbrev B₀ChartOf (ϖ : O) : Type :=
  finiteChart O (xOneGenCoord O hM'4 hM') ⧸
    Ideal.span {algebraMap O (finiteChart O (xOneGenCoord O hM'4 hM')) ϖ}

/-- Open immersion `Spec (.of B₀ChartOf) ⟶ X₀_k`. -/
def V_ssChartOf {ϖ : O} (hϖ : Irreducible ϖ) :
    Spec (.of (B₀ChartOf O hM'4 hM' ϖ)) ⟶ X₀_kOf O hM'4 hM' :=
  specialFiberOpenImmersionOfChart O hϖ (ιFinite O (xOneGenCoord O hM'4 hM'))
    (ιFinite_over O (xOneGenCoord O hM'4 hM'))

lemma isOpenImmersion_V_ssChartOf {ϖ : O} (hϖ : Irreducible ϖ) :
    IsOpenImmersion (V_ssChartOf O hM'4 hM' hϖ) :=
  isOpenImmersion_specialFiberOpenImmersionOfChart O hϖ _ _

/-- Supersingular closed point `x₀_chart : Spec (.of B₀ChartOf)` lying over `(ϖ, j - 1728)`. -/
theorem exists_supersingular_point_chart {ϖ : O} (hϖ : Irreducible ϖ) :
    ∃ x₀ : Spec (.of (B₀ChartOf O hM'4 hM' ϖ)),
      x₀.asIdeal.IsMaximal ∧
        Ideal.Quotient.mk _ ((xOneGenCoord O hM'4 hM').integralClosureAdjoinGen O) ∈ x₀.asIdeal := by
  let u := xOneGenCoord O hM'4 hM'
  let A_fin := Algebra.adjoin O {(u : xOneField O M')}
  let e_fin := adjoinCoordGenEquivPoly O hM'4 hM'
  let k := ResidueField O
  let φ₀ : A_fin →+* k := (algebraMap O k).comp ((Polynomial.evalRingHom 0).comp e_fin.toRingHom)
  have hsurj : Function.Surjective φ₀ := fun y ↦ by
    obtain ⟨r, rfl⟩ := residue_surjective (R := O) y
    refine ⟨algebraMap O A_fin r, ?_⟩
    change algebraMap O k (Polynomial.eval 0 (e_fin (algebraMap O A_fin r))) = residue O r
    rw [e_fin.commutes, Polynomial.algebraMap_eq, Polynomial.eval_C, ResidueField.algebraMap_eq]
  let m₀ : Ideal A_fin := RingHom.ker φ₀
  have hm₀_max : m₀.IsMaximal := RingHom.ker_isMaximal_of_surjective φ₀ hsurj
  have _ : Module.Finite A_fin (finiteChart O u) := finite_xOneGenFiniteChart O hM'4 hM'
  have _ : Algebra.IsIntegral A_fin (finiteChart O u) :=
    Algebra.IsIntegral.of_finite A_fin (finiteChart O u)
  have hinj : Function.Injective (algebraMap A_fin (finiteChart O u)) := fun _ _ h ↦ by
    have hval : (algebraMap A_fin (finiteChart O u) _ : xOneField O M') =
        (algebraMap A_fin (finiteChart O u) _ : xOneField O M') := congrArg Subtype.val h
    exact Subtype.ext hval
  obtain ⟨P, _, hP_prime, hP_over⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral m₀ (⊥ : Ideal (finiteChart O u)) (by
      rw [Ideal.under_def, Ideal.comap_bot_of_injective _ hinj]; exact bot_le)
  have hP_max : P.IsMaximal :=
    Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (algebraMap A_fin (finiteChart O u))
      (Algebra.IsIntegral.isIntegral (R := A_fin)) P (by
        change (P.under A_fin).IsMaximal
        rw [hP_over]; exact hm₀_max)
  have hϖ_mem : algebraMap O (finiteChart O u) ϖ ∈ P := by
    have hmem0 : algebraMap O A_fin ϖ ∈ m₀ := by
      rw [RingHom.mem_ker]
      change algebraMap O k (Polynomial.eval 0 (e_fin (algebraMap O A_fin ϖ))) = 0
      rw [e_fin.commutes, Polynomial.algebraMap_eq, Polynomial.eval_C,
        ResidueField.algebraMap_eq, residue_eq_zero_iff]
      exact (eq_maximalIdeal (PrincipalIdealRing.isMaximal_of_irreducible hϖ)) ▸ Ideal.subset_span rfl
    rw [← hP_over, Ideal.under_def, Ideal.mem_comap,
      ← IsScalarTower.algebraMap_apply O A_fin (finiteChart O u)] at hmem0
    exact hmem0
  have hu_mem : u.integralClosureAdjoinGen O ∈ P := by
    have hu_in : (u : xOneField O M') ∈ A_fin := Algebra.subset_adjoin rfl
    have hX : e_fin ⟨(u : xOneField O M'), hu_in⟩ = Polynomial.X := by
      change (AlgEquiv.ofInjective (polyToXOneFieldGen O hM'4 hM')
        (polyToXOneFieldGen_injective O hM'4 hM')).symm
        ⟨(u : xOneField O M'), ⟨Polynomial.X, by simp [polyToXOneFieldGen, u]⟩⟩ = Polynomial.X
      have hpt : (⟨(u : xOneField O M'), ⟨Polynomial.X, by simp [polyToXOneFieldGen, u]⟩⟩ :
            (polyToXOneFieldGen O hM'4 hM').range) =
          (AlgEquiv.ofInjective (polyToXOneFieldGen O hM'4 hM')
            (polyToXOneFieldGen_injective O hM'4 hM')) Polynomial.X := by
        ext1
        exact (by simp [polyToXOneFieldGen, u] :
          (u : xOneField O M') = polyToXOneFieldGen O hM'4 hM' Polynomial.X).trans
          (AlgEquiv.ofInjective_apply _ _ _).symm
      rw [hpt, AlgEquiv.symm_apply_apply]
    have hmem0 : (⟨(u : xOneField O M'), hu_in⟩ : A_fin) ∈ m₀ := by
      rw [RingHom.mem_ker]
      simp [φ₀, hX]
    rw [← hP_over, Ideal.under_def, Ideal.mem_comap] at hmem0
    have heq : algebraMap A_fin (finiteChart O u) ⟨(u : xOneField O M'), hu_in⟩ =
        u.integralClosureAdjoinGen O := by
      ext1; simp
    rwa [heq] at hmem0
  let I := Ideal.span {algebraMap O (finiteChart O u) ϖ}
  have hI_le : I ≤ P := (Ideal.span_singleton_le_iff_mem P).mpr hϖ_mem
  let qHom : B₀ChartOf O hM'4 hM' ϖ →+* (finiteChart O u ⧸ P) :=
    Ideal.Quotient.lift I (Ideal.Quotient.mk P) fun x hx ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr (hI_le hx)
  have hq_surj : Function.Surjective qHom := fun y ↦ by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk I x, rfl⟩
  let Q : Ideal (B₀ChartOf O hM'4 hM' ϖ) := RingHom.ker qHom
  let _ : P.IsMaximal := hP_max
  let _ : Field (finiteChart O u ⧸ P) := Ideal.Quotient.field P
  have hQ_max : Q.IsMaximal := RingHom.ker_isMaximal_of_surjective qHom hq_surj
  have hu_Q : Ideal.Quotient.mk I (u.integralClosureAdjoinGen O) ∈ Q := by
    rw [RingHom.mem_ker]
    change Ideal.Quotient.mk P (u.integralClosureAdjoinGen O) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hu_mem
  exact ⟨⟨Q, hQ_max.isPrime⟩, hQ_max, hu_Q⟩

end FixedLevel

end Lib.HilbertModularForms.Geometry.Classical.X1
