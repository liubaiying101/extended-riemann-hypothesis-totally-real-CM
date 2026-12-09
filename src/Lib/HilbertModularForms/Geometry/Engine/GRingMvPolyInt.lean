module

public import TauCeti.RingTheory.RegularLocalRing.GRing
import Lib.HilbertModularForms.Geometry.Engine.GRingMvPolyCharP
import Lib.HilbertModularForms.Geometry.Engine.GRingMvPolyCharZero
import Lib.HilbertModularForms.Geometry.Engine.GRingSurjective
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# `ℤ[x₁..xₙ]`, Finite-Type `ℤ`-Algebras, and Localizations Are G-Rings (`G3`)

Combines `GRingSurjective`, `GRingMvPolyCharP`, `GRingMvPolyCharZero`, and
`AnalyticallyNormalOfGRing` to prove:
- `isGRing_mvPolynomial_int`: `IsGRing (MvPolynomial (Fin n) ℤ)`;
- `isGRing_of_finiteType_int`: `IsGRing S` for every finite-type `ℤ`-algebra `S`;
- `isGRing_of_finiteType_of_isLocalization_finiteType_int`: `IsGRing` for finite-type algebras over
  localizations of finite-type `ℤ`-algebras (covering `ℤ[1/N]`, `ℤ_{(p)}`, `𝔽_p`, `𝒪_K[1/N]`).
-/

@[expose] public section

noncomputable section

open IsLocalRing TauCeti.Excellence

namespace Lib.HilbertModularForms.Geometry.Engine

private lemma mvPolynomial_zmod_map_surjective (n p : ℕ) :
    Function.Surjective (MvPolynomial.map (Int.castRingHom (ZMod p)) :
      MvPolynomial (Fin n) ℤ →+* MvPolynomial (Fin n) (ZMod p)) :=
  MvPolynomial.map_surjective _ ZMod.intCast_surjective

private lemma mvPolynomial_zmod_map_ker (n p : ℕ) :
    RingHom.ker (MvPolynomial.map (Int.castRingHom (ZMod p)) :
      MvPolynomial (Fin n) ℤ →+* MvPolynomial (Fin n) (ZMod p)) =
      Ideal.span {(p : MvPolynomial (Fin n) ℤ)} := by
  ext f
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, MvPolynomial.ext_iff]
  change (∀ d, (MvPolynomial.map (Int.castRingHom (ZMod p)) f).coeff d = (0 : MvPolynomial (Fin n) (ZMod p)).coeff d) ↔ _
  simp only [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
    eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨fun h ↦ ⟨∑ d ∈ f.support, MvPolynomial.monomial d (f.coeff d / (p : ℤ)), ?_⟩, ?_⟩
  · ext d
    rw [show (p : MvPolynomial (Fin n) ℤ) = MvPolynomial.C (p : ℤ) from by simp,
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
    split_ifs with hd
    · exact (Int.mul_ediv_cancel' (h d)).symm
    · simp [MvPolynomial.notMem_support_iff.mp (by simpa using hd)]
  · rintro ⟨g, rfl⟩ d
    rw [show (p : MvPolynomial (Fin n) ℤ) = MvPolynomial.C (p : ℤ) from by simp,
      MvPolynomial.coeff_C_mul]
    exact dvd_mul_right _ _

private lemma geometricallyRegular_fiber_adicCompletion_mvPolynomial_charP (n p : ℕ) [Fact p.Prime]
    (q : Ideal (MvPolynomial (Fin n) ℤ)) [q.IsPrime]
    (P : Ideal (Localization.AtPrime q)) [P.IsPrime] [CharP P.ResidueField p] :
    GeometricallyRegular P.ResidueField
      (P.Fiber (AdicCompletion (maximalIdeal (Localization.AtPrime q))
        (Localization.AtPrime q))) := by
  let π := (MvPolynomial.map (Int.castRingHom (ZMod p)) :
    MvPolynomial (Fin n) ℤ →+* MvPolynomial (Fin n) (ZMod p))
  have hπ : Function.Surjective π := mvPolynomial_zmod_map_surjective n p
  have hp_P : (p : Localization.AtPrime q) ∈ P := by
    rw [← Ideal.ker_algebraMap_residueField P, RingHom.mem_ker]
    simp
  have hp_q : (p : MvPolynomial (Fin n) ℤ) ∈ q := by
    have hp_max : (algebraMap (MvPolynomial (Fin n) ℤ) (Localization.AtPrime q))
        (p : MvPolynomial (Fin n) ℤ) ∈ maximalIdeal (Localization.AtPrime q) := by
      rw [map_natCast]
      exact IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance) hp_P
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime q) q _).mp hp_max
  have hker_q : RingHom.ker π ≤ q := by
    rw [mvPolynomial_zmod_map_ker, Ideal.span_singleton_le_iff_mem]
    exact hp_q
  let qbar : Ideal (MvPolynomial (Fin n) (ZMod p)) := q.map π
  have : qbar.IsPrime := Ideal.map_isPrime_of_surjective hπ hker_q
  let A := Localization.AtPrime q
  let J : Ideal A := (RingHom.ker π).map (algebraMap _ A)
  have hJ : J ≤ P := by
    dsimp [J]
    rw [mvPolynomial_zmod_map_ker, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
    simpa using hp_P
  have hJ_max : J ≤ maximalIdeal A :=
    hJ.trans (IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance))
  have : Nontrivial (A ⧸ J) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top hJ_max)
  have : IsLocalRing (A ⧸ J) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  have hcomap : qbar.comap π = q := by
    dsimp [qbar]
    rw [Ideal.comap_map_of_surjective π hπ q]
    exact sup_eq_left.mpr hker_q
  have hsub : Submonoid.map π q.primeCompl = qbar.primeCompl := by
    ext y
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨x, hx, rfl⟩
      exact fun h ↦ hx (hcomap ▸ Ideal.mem_comap.mpr h)
    · obtain ⟨x, rfl⟩ := hπ y
      exact ⟨x, fun hx ↦ hy (Ideal.mem_map_of_mem π hx), rfl⟩
  let φ : A →+* Localization.AtPrime qbar :=
    IsLocalization.map (Localization.AtPrime qbar) π (hsub.symm ▸ q.primeCompl.le_comap_map)
  have hloc : IsLocalization (Submonoid.map π q.primeCompl) (Localization.AtPrime qbar) := by
    rw [hsub]; infer_instance
  have hsurj : Function.Surjective φ :=
    IsLocalization.map_surjective_of_surjective (M := q.primeCompl) (S := A)
      (Q := Localization.AtPrime qbar) (g := π) hπ
  have hker : RingHom.ker φ = J := IsLocalization.ker_map (Localization.AtPrime qbar) π hsub
  let e : (A ⧸ J) ≃+* Localization.AtPrime qbar :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  have : IsGRing (MvPolynomial (Fin n) (ZMod p)) := isGRing_mvPolynomial_zmod n p
  have hreg : RegularAlgebraMap (A ⧸ J) (AdicCompletion (maximalIdeal (A ⧸ J)) (A ⧸ J)) :=
    e.symm.regularAlgebraMap_adicCompletion (IsLocalRing.map_ringEquiv_maximalIdeal e.symm)
  exact (geometricallyRegular_fiber_adicCompletion_quotient_iff J hJ_max P hJ).mp inferInstance

/-- `MvPolynomial (Fin n) ℤ` is a G-ring for every `n : ℕ`. -/
theorem isGRing_mvPolynomial_int (n : ℕ) : IsGRing (MvPolynomial (Fin n) ℤ) := by
  refine isGRing_iff.mpr ⟨inferInstance, fun q _ P _ ↦ ?_⟩
  rcases CharP.exists P.ResidueField with ⟨p, hp⟩
  rcases Nat.eq_zero_or_pos p with rfl | hp_pos
  · have : CharZero P.ResidueField := CharP.charP_to_charZero P.ResidueField
    exact geometricallyRegular_fiber_adicCompletion_mvPolynomial_charZero n q P
  · have : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero P.ResidueField p).resolve_right hp_pos.ne'⟩
    exact geometricallyRegular_fiber_adicCompletion_mvPolynomial_charP n p q P

/-- Every finite-type `ℤ`-algebra is a G-ring. -/
theorem isGRing_of_finiteType_int (S : Type*) [CommRing S] [Algebra ℤ S] [Algebra.FiniteType ℤ S] :
    IsGRing S :=
  isGRing_of_finiteType_of_mvPolynomial isGRing_mvPolynomial_int

/-- Every finite-type algebra over a localization of a finite-type `ℤ`-algebra (e.g., `ℤ[1/N]`,
`ℤ_{(p)}`, `𝔽_p`, `𝒪_K[1/N]`) is a G-ring. -/
theorem isGRing_of_finiteType_of_isLocalization_finiteType_int
    {R₀ R S : Type*} [CommRing R₀] [CommRing R] [CommRing S]
    [Algebra ℤ R₀] [Algebra.FiniteType ℤ R₀] [Algebra R₀ R] (M : Submonoid R₀) [IsLocalization M R]
    [Algebra R S] [Algebra.FiniteType R S] : IsGRing S := by
  refine isGRing_of_finiteType_of_mvPolynomial (R := R) fun n ↦ ?_
  let := MvPolynomial.algebraMvPolynomial (σ := Fin n) (R := R₀) (S := R)
  let M' : Submonoid (MvPolynomial (Fin n) R₀) := M.map MvPolynomial.C
  have : IsGRing (MvPolynomial (Fin n) R₀) :=
    isGRing_of_finiteType_int (MvPolynomial (Fin n) R₀)
  have : IsLocalization M' (MvPolynomial (Fin n) R) :=
    MvPolynomial.isLocalization M R
  exact IsGRing.of_isLocalization M'

end Lib.HilbertModularForms.Geometry.Engine
