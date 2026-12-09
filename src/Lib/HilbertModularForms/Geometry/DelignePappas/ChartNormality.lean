module

public import Lib.HilbertModularForms.Geometry.DelignePappas.RamifiedChart
public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.RingTheory.SerreCondition.Basic
import Lib.HilbertModularForms.Geometry.DelignePappas.ChartFlatSyntomic
import Lib.HilbertModularForms.Geometry.DelignePappas.CodimTwoSmooth
import Lib.HilbertModularForms.Geometry.DelignePappas.SeparableSmooth
import Mathlib.Tactic.Lemma
import TauCeti.RingTheory.SerreCondition.Normal
import TauCeti.RingTheory.Smooth.Regular
import TauCeti.RingTheory.Syntomic.CohenMacaulay

/-!
# Serre's Criterion and Normality on Individual Deligne–Pappas Charts

Proves normality of both:
* the special-fiber chart `Spec (DPChartRing (T^{r+s}) r s)` over any field `K`, and
* the Eisenstein chart `Spec (DPChartRing E r s)` over any DVR `R` (with `E` separable over
  `FractionRing R`),
via Serre's criterion `(R₁) + (S₂)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry TensorProduct Polynomial
open TauCeti TauCeti.AlgebraicGeometry

namespace Lib.HilbertModularForms.Geometry.DelignePappas

universe u

/-- Over any field `K` and any monic `E ∈ K[T]` of degree `r + s`, the chart ring
`DPChartRing E r s` satisfies Serre's condition `(S₂)`. -/
theorem satisfiesSerreS_two_dpChartRing_field {K : Type u} [Field K] {E : Polynomial K} {r s : ℕ}
    (hE : E.Monic) (hdeg : E.natDegree = r + s) :
    Module.SatisfiesSerreS 2 (DPChartRing E r s) (DPChartRing E r s) := by
  have := isStandardSyntomic_dpChartRing hE hdeg
  have := this.finitePresentation
  have : IsNoetherianRing (DPChartRing E r s) := Algebra.FiniteType.isNoetherianRing K _
  exact (TauCeti.Ring.isCohenMacaulay_iff_forall_satisfiesSerreS.mp
    (TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension.isCohenMacaulay
      (n := r + s) (R := K) (S := DPChartRing E r s))) 2

/-- Over any field `K`, the special-fiber chart `Spec (DPChartRing (T^{r+s}) r s)` is a normal
scheme (Serre's criterion `R₁ + S₂`). -/
theorem isNormalScheme_spec_dpChartRing_pow {K : Type u} [Field K] (r s : ℕ) :
    IsNormalScheme (Spec (.of (DPChartRing (Polynomial.X ^ (r + s) : Polynomial K) r s))) := by
  have hE : (Polynomial.X ^ (r + s) : Polynomial K).Monic := Polynomial.monic_X_pow _
  have hdeg : (Polynomial.X ^ (r + s) : Polynomial K).natDegree = r + s :=
    Polynomial.natDegree_X_pow _
  have := (isStandardSyntomic_dpChartRing hE hdeg).finitePresentation
  have : IsNoetherianRing (DPChartRing (Polynomial.X ^ (r + s) : Polynomial K) r s) :=
    Algebra.FiniteType.isNoetherianRing K _
  exact (isNormalScheme_Spec_iff_forall_localization _).mpr
    (TauCeti.forall_isDomain_and_isIntegrallyClosed_iff_satisfiesSerreR_one_and_satisfiesSerreS_two.mpr
      ⟨satisfiesSerreR_one_dpChartRing_pow r s, satisfiesSerreS_two_dpChartRing_field hE hdeg⟩)

lemma exists_isPrime_atPrime_algEquiv {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] (M : Submonoid R) [IsLocalization M S] (q : Ideal R) [q.IsPrime]
    (hd : Disjoint (M : Set R) ↑q) :
    ∃ (q' : Ideal S) (_ : q'.IsPrime), q'.under R = q ∧
      Nonempty (Localization.AtPrime q ≃ₐ[R] Localization.AtPrime q') := by
  have hq' : (Ideal.map (algebraMap R S) q).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint M S q inferInstance hd
  have hu : (Ideal.map (algebraMap R S) q).comap (algebraMap R S) = q :=
    IsLocalization.under_map_of_isPrime_disjoint M S inferInstance hd
  have hloc : IsLocalization ((Ideal.map (algebraMap R S) q).comap (algebraMap R S)).primeCompl
      (Localization.AtPrime (Ideal.map (algebraMap R S) q)) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M _ _
  have hpc : ((Ideal.map (algebraMap R S) q).comap (algebraMap R S)).primeCompl = q.primeCompl :=
    SetLike.coe_injective (by simp [hu])
  have hloc' : IsLocalization q.primeCompl (Localization.AtPrime (Ideal.map (algebraMap R S) q)) :=
    hpc ▸ hloc
  exact ⟨Ideal.map (algebraMap R S) q, hq', hu, ⟨IsLocalization.algEquiv q.primeCompl _ _⟩⟩

lemma isRegularLocalRing_of_mem_uniformizer_of_isField_quot {R B : Type u} [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] [CommRing B] [Algebra R B] [IsNoetherianRing B]
    [Module.Flat R B] {π : R} (hπ : Irreducible π) (q : Ideal B) [q.IsPrime] (hq : q.height ≤ 1)
    (hmem : algebraMap R B π ∈ q)
    (hfield : ∀ (q₀ : Ideal (B ⧸ (Ideal.span {algebraMap R B π} : Ideal B))) [q₀.IsPrime],
      q₀.height = 0 → IsField (Localization.AtPrime q₀)) :
    IsRegularLocalRing (Localization.AtPrime q) := by
  let πB : B := algebraMap R B π
  have hinj : Function.Injective (LinearMap.mul R R π) := fun a b hab ↦
    mul_left_cancel₀ hπ.ne_zero hab
  have hπB : πB ∈ nonZeroDivisors B := mem_nonZeroDivisors_iff_left.mpr fun b hb ↦ by
    have hrt := Module.Flat.rTensor_preserves_injective_linearMap (M := B) (LinearMap.mul R R π) hinj
    have hb' : π ⊗ₜ[R] b = (0 : R ⊗[R] B) := (Algebra.TensorProduct.lid R B).injective (by
      rw [map_zero, Algebra.TensorProduct.lid_tmul, Algebra.smul_def, ← hb])
    have h0 : (LinearMap.mul R R π).rTensor B (1 ⊗ₜ b) = (LinearMap.mul R R π).rTensor B 0 := by
      simpa [Algebra.smul_def] using hb'
    simpa using congrArg (Algebra.TensorProduct.lid R B) (hrt h0)
  let Bq := Localization.AtPrime q
  have : IsNoetherianRing Bq := IsLocalization.isNoetherianRing q.primeCompl Bq inferInstance
  let πq := algebraMap B Bq πB
  have hπq : πq ∈ nonZeroDivisors Bq :=
    IsLocalization.nonZeroDivisors_le_comap q.primeCompl Bq hπB
  let I : Ideal B := Ideal.span {πB}
  let φ : B →+* B ⧸ I := Ideal.Quotient.mk I
  have hφsurj : Function.Surjective φ := Ideal.Quotient.mk_surjective
  have hkerφ : RingHom.ker φ = I := Ideal.mk_ker
  have hle_q : RingHom.ker φ ≤ q := by rw [hkerφ]; exact (Ideal.span_singleton_le_iff_mem q).mpr hmem
  let q₀ := q.map φ
  have hq₀p : q₀.IsPrime := Ideal.map_isPrime_of_surjective hφsurj hle_q
  have hq₀com : q₀.comap φ = q :=
    (Ideal.comap_map_of_surjective φ hφsurj q).trans (sup_eq_left.mpr (by
      rwa [← RingHom.ker_eq_comap_bot]))
  have hq₀0 : q₀.height = 0 := by
    rw [Ideal.height_eq_zero_iff]
    refine ⟨⟨hq₀p, bot_le⟩, fun p₀ hp₀ hp₀le ↦ ?_⟩
    have := hp₀.1
    let p := p₀.comap φ
    have hpp : p.IsPrime := Ideal.IsPrime.comap φ
    have hp_le_q : p ≤ q := hq₀com ▸ Ideal.comap_mono hp₀le
    by_contra hnot
    have hplt : p < q := lt_of_le_of_ne hp_le_q fun hpeq ↦ hnot (by
      rw [← Ideal.map_comap_of_surjective φ hφsurj p₀, ← Ideal.map_comap_of_surjective φ hφsurj q₀]
      exact le_of_eq (congrArg (Ideal.map φ) (hq₀com.symm ▸ hpeq.symm)))
    have hp1 : 1 ≤ p.height := (Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors hπB).trans
      (Ideal.height_mono ((Ideal.span_singleton_le_iff_mem _).mpr
        (Ideal.mem_comap.mpr (by simp [φ, I, Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mem_span_singleton_self _)]))))
    have hlt := Ideal.height_add_one_le_of_lt_of_isPrime hplt
    have hq2 : 2 ≤ q.height := by
      grw [← hp1] at hlt
      simpa [one_add_one_eq_two] using hlt
    exact absurd (hq2.trans hq) (by decide)
  have hfield₀ := hfield q₀ hq₀0
  have hT : q.primeCompl.map φ = q₀.primeCompl := by
    simpa [hq₀com] using Ideal.map_primeCompl_comap_of_surjective φ hφsurj q₀
  have : IsLocalization (q.primeCompl.map φ) (Localization.AtPrime q₀) := by
    rw [hT]; infer_instance
  let ψ : Bq →+* Localization.AtPrime q₀ :=
    IsLocalization.map (Localization.AtPrime q₀) φ (hT ▸ q.primeCompl.le_comap_map)
  have hψsurj : Function.Surjective ψ := IsLocalization.map_surjective_of_surjective _ _ _ hφsurj
  have hkerψ : RingHom.ker ψ = Ideal.span {πq} := by
    rw [IsLocalization.ker_map _ φ hT, hkerφ, Ideal.map_span, Set.image_singleton]
  have hfieldq : IsField (Bq ⧸ Ideal.span {πq}) :=
    ((Ideal.quotEquivOfEq hkerψ.symm).trans
      (RingHom.quotientKerEquivOfSurjective hψsurj)).toMulEquiv.isField hfield₀
  have hmaxq : IsLocalRing.maximalIdeal Bq = Ideal.span {πq} :=
    (IsLocalRing.eq_maximalIdeal
      ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mpr hfieldq)).symm
  exact TauCeti.IsRegularLocalRing.of_maximalIdeal_eq_span_singleton hπq hmaxq

/-- Over a DVR `R` with monic Eisenstein `E ∈ R[T]` separable over `FractionRing R`, the chart
ring `DPChartRing E r s` satisfies Serre's condition `(R₁)`. -/
theorem satisfiesSerreR_one_dpChartRing_eisenstein {R : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {E : Polynomial R} {r s : ℕ}
    (hE : E.Monic) (hdeg : E.natDegree = r + s)
    (heis : E.IsEisensteinAt (IsLocalRing.maximalIdeal R))
    (hsep : (E.map (algebraMap R (FractionRing R))).Separable) :
    Ring.SatisfiesSerreR 1 (DPChartRing E r s) := by
  let B := DPChartRing E r s
  have hsyn := isStandardSyntomic_dpChartRing hE hdeg
  have := hsyn.finitePresentation
  have := flat_dpChartRing hE hdeg
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing R B
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  refine Ring.satisfiesSerreR_iff.2 fun q _ hq ↦ ?_
  by_cases hmem : algebraMap R B π ∈ q
  · refine isRegularLocalRing_of_mem_uniformizer_of_isField_quot hπ q hq hmem fun q₀ hq₀ hq₀0 ↦ ?_
    have hmaxR : IsLocalRing.maximalIdeal R = Ideal.span {π} :=
      (IsLocalRing.eq_maximalIdeal (((Ideal.span_singleton_prime hπ.ne_zero).mpr
        hπ.prime).isMaximal (Ideal.span_singleton_eq_bot.not.mpr hπ.ne_zero))).symm
    let k := IsLocalRing.ResidueField R
    obtain ⟨ek⟩ := exists_algEquiv_dpChartRing_baseChange (R' := k) E r s
    have hEmap : E.map (algebraMap R k) = Polynomial.X ^ (r + s) := by
      ext n
      rcases eq_or_ne n (r + s) with rfl | hn
      · rw [Polynomial.coeff_map, Polynomial.coeff_X_pow_self, ← hdeg, hE.coeff_natDegree, map_one]
      · rw [Polynomial.coeff_map, Polynomial.coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h hn]
        rcases lt_or_gt_of_ne hn with hlt | hgt
        · rw [← RingHom.mem_ker, IsLocalRing.ResidueField.algebraMap_eq, IsLocalRing.ker_residue]
          exact heis.mem (hdeg ▸ hlt)
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg ▸ hgt), map_zero]
    rw [hEmap] at ek
    let eqk : (B ⧸ (Ideal.span {algebraMap R B π} : Ideal B)) ≃+*
        DPChartRing (Polynomial.X ^ (r + s) : Polynomial k) r s :=
      (Ideal.quotEquivOfEq (show (Ideal.span {algebraMap R B π} : Ideal B) =
          (IsLocalRing.maximalIdeal R).map (algebraMap R B) by
        rw [hmaxR, Ideal.map_span, Set.image_singleton])).trans
        ((Algebra.TensorProduct.quotIdealMapEquivQuotTensor B
          (IsLocalRing.maximalIdeal R)).toRingEquiv.trans ek.toRingEquiv)
    let : Algebra (B ⧸ (Ideal.span {algebraMap R B π} : Ideal B))
        (DPChartRing (Polynomial.X ^ (r + s) : Polynomial k) r s) := eqk.toRingHom.toAlgebra
    have : IsLocalization (⊥ : Submonoid (B ⧸ (Ideal.span {algebraMap R B π} : Ideal B)))
        (B ⧸ (Ideal.span {algebraMap R B π} : Ideal B)) := IsLocalization.self bot_le
    have : IsLocalization (⊥ : Submonoid (B ⧸ (Ideal.span {algebraMap R B π} : Ideal B)))
        (DPChartRing (Polynomial.X ^ (r + s) : Polynomial k) r s) :=
      IsLocalization.isLocalization_of_algEquiv ⊥ (AlgEquiv.ofRingEquiv (f := eqk) fun _ ↦ rfl)
    obtain ⟨q₁, hq₁p, hq₁u, ⟨e₁⟩⟩ :=
      exists_isPrime_atPrime_algEquiv
        (S := DPChartRing (Polynomial.X ^ (r + s) : Polynomial k) r s) (⊥ : Submonoid _) q₀
        (Set.disjoint_left.mpr fun _ hx ↦ by
          simpa using hx ▸ Ideal.IsPrime.one_notMem ‹q₀.IsPrime›)
    have : q₁.IsPrime := hq₁p
    have hq₁0 : q₁.height = 0 := by
      rw [← IsLocalization.height_under (R := B ⧸ Ideal.span {algebraMap R B π})
        (⊥ : Submonoid _) q₁, hq₁u, hq₀0]
    have := Ring.satisfiesSerreR_iff.1 (satisfiesSerreR_one_dpChartRing_pow (K := k) r s) q₁
      (hq₁0.le.trans zero_le_one)
    have : Ring.KrullDimLE 0 (Localization.AtPrime q₁) := Ring.krullDimLE_iff.mpr <| by
      rw [IsLocalization.AtPrime.ringKrullDim_eq_height q₁, hq₁0]; rfl
    exact e₁.toMulEquiv.isField (Ring.KrullDimLE.isField_of_isReduced (R := Localization.AtPrime q₁))
  · let K := FractionRing R
    let M := Algebra.algebraMapSubmonoid B (nonZeroDivisors R)
    let eK := Localization.tensorRightAlgEquiv (nonZeroDivisors R) B
    have hd : Disjoint (M : Set B) q := by
      rw [Set.disjoint_left]
      rintro _ ⟨r, hr, rfl⟩ hrq
      obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
        (nonZeroDivisors.ne_zero hr) hπ
      rw [map_mul, map_pow] at hrq
      have hpow : algebraMap R B π ^ n ∈ q := by
        simpa [← map_mul, ← mul_assoc] using q.mul_mem_left (algebraMap R B (u⁻¹ : Rˣ)) hrq
      exact hmem (‹q.IsPrime›.mem_of_pow_mem n hpow)
    obtain ⟨q', hq'p, -, ⟨e⟩⟩ := exists_isPrime_atPrime_algEquiv (S := Localization M) M q hd
    have : q'.IsPrime := hq'p
    obtain ⟨eK'⟩ := exists_algEquiv_dpChartRing_baseChange (R' := K) E r s
    have := smooth_dpChartRing_of_separable (hE.map _) (by rw [hE.natDegree_map, hdeg]) hsep
    have : Algebra.Smooth K (Localization M) := Algebra.Smooth.of_equiv (eK'.symm.trans eK)
    have : IsRegularRing (Localization M) := TauCeti.IsRegularRing.of_smooth (R := K)
    have : IsRegularLocalRing (Localization.AtPrime q') :=
      IsRegularRing.isRegularLocalRing_localization q'
    exact IsRegularLocalRing.of_ringEquiv e.symm.toRingEquiv

/-- Over a DVR `R` with monic Eisenstein `E ∈ R[T]` separable over `FractionRing R`, the chart
`Spec (DPChartRing E r s)` is a normal scheme. -/
theorem isNormalScheme_spec_dpChartRing_eisenstein {R : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {E : Polynomial R} {r s : ℕ}
    (hE : E.Monic) (hdeg : E.natDegree = r + s)
    (heis : E.IsEisensteinAt (IsLocalRing.maximalIdeal R))
    (hsep : (E.map (algebraMap R (FractionRing R))).Separable) :
    IsNormalScheme (Spec (.of (DPChartRing E r s))) := by
  have := (isStandardSyntomic_dpChartRing hE hdeg).finitePresentation
  have : IsNoetherianRing (DPChartRing E r s) := Algebra.FiniteType.isNoetherianRing R _
  have := TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension.isCohenMacaulay
    (n := r + s) (R := R) (S := DPChartRing E r s)
    (h := isStandardSyntomic_dpChartRing hE hdeg)
  have hS2 : Module.SatisfiesSerreS 2 (DPChartRing E r s) (DPChartRing E r s) :=
    TauCeti.Ring.isCohenMacaulay_iff_forall_satisfiesSerreS.mp this 2
  exact (isNormalScheme_Spec_iff_forall_localization _).mpr
    (TauCeti.forall_isDomain_and_isIntegrallyClosed_iff_satisfiesSerreR_one_and_satisfiesSerreS_two.mpr
      ⟨satisfiesSerreR_one_dpChartRing_eisenstein hE hdeg heis hsep, hS2⟩)

end Lib.HilbertModularForms.Geometry.DelignePappas
