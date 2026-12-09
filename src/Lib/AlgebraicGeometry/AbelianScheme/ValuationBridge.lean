module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.AlgebraicGeometry.AbelianScheme.AbelianVariety
public import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange
public import TauCeti.RingTheory.Henselian.IntegrallyClosed
public import TauCeti.RingTheory.Henselian.Strict
import Mathlib.Tactic.TypeStar

/-!
# Valuation extensions and base-change points for abelian schemes

1. Extending embeddings `ι₀ : E →+* K` along finite DVR extensions `V → V'` and restricting to a
   valuation subring `R` of `K`.
2. Strict henselianity and algebraically closed residue field for valuation subrings of
   algebraically closed fields.
3. Field base changes of abelian schemes (`abelianVarietyOfBaseChange`) and multiplicative
   identification of base-change points (`baseChangePointsMulEquiv`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory Over
open TauCeti.AlgebraicGeometry TauCeti.GroupScheme
open scoped CategoryTheory.MonObj

namespace Lib.AlgebraicGeometry.AbelianScheme

/-- Extend `ι₀ : E →+* K` into an algebraically closed field `K` along a finite extension of
DVRs `V → V'` with fraction fields `E → E'`. -/
theorem exists_ringHom_extend_of_finite
    {V V' E E' K : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing V'] [IsDomain V'] [Algebra V V'] [Module.Finite V V']
    [Field E] [Algebra V E] [IsFractionRing V E]
    [Field E'] [Algebra V' E'] [IsFractionRing V' E']
    [Algebra E E'] [Algebra V E'] [IsScalarTower V V' E'] [IsScalarTower V E E']
    [Field K] [IsAlgClosed K] (ι₀ : E →+* K) :
    ∃ ι' : E' →+* K, ι'.comp (algebraMap E E') = ι₀ := by
  let : Algebra E K := ι₀.toAlgebra
  have : Algebra.IsAlgebraic E E' := ⟨fun x ↦ by
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := V') x
    have hint (v : V') : IsIntegral E (algebraMap V' E' v) :=
      ((Algebra.IsIntegral.isIntegral (R := V) v).map
        (IsScalarTower.toAlgHom V V' E')).tower_top
    let F := IntermediateField.adjoin E ({algebraMap V' E' b} : Set E')
    have : FiniteDimensional E F := IntermediateField.adjoin.finiteDimensional (hint b)
    have hinv : IsIntegral E (algebraMap V' E' b)⁻¹ :=
      (Algebra.IsIntegral.isIntegral (R := E) (⟨(algebraMap V' E' b)⁻¹,
        inv_mem (IntermediateField.subset_adjoin E _ rfl)⟩ : F)).map F.val
    rw [div_eq_mul_inv]; exact ((hint a).mul hinv).isAlgebraic⟩
  exact ⟨(IsAlgClosed.lift : E' →ₐ[E] K).toRingHom,
    RingHom.ext fun x ↦ (IsAlgClosed.lift : E' →ₐ[E] K).commutes x⟩

/-- Given a local homomorphism `ψ : V →+* R` into a valuation subring `R` of `K` compatible with
`ι₀ : E →+* K`, a finite DVR extension `V'` of `V` with compatible `ι' : E' →+* K` maps into `R`
via a local homomorphism `ψ' : V' →+* R`. -/
def extensionValuationSubringHom
    {V V' E E' K : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing V'] [IsDomain V'] [IsDiscreteValuationRing V']
    [Algebra V V'] [Module.Finite V V'] [IsLocalHom (algebraMap V V')]
    [Field E] [Algebra V E] [IsFractionRing V E]
    [Field E'] [Algebra V' E'] [IsFractionRing V' E']
    [Algebra E E'] [Algebra V E'] [IsScalarTower V V' E'] [IsScalarTower V E E']
    [Field K] {R : ValuationSubring K} {ι₀ : E →+* K}
    (ψ : V →+* R) (hψ_eq : ∀ a, (ψ a : K) = ι₀ (algebraMap V E a))
    (hψ_local : IsLocalHom ψ)
    (ι' : E' →+* K) (hι' : ι'.comp (algebraMap E E') = ι₀) :
    { ψ' : V' →+* R // (∀ a, (ψ' a : K) = ι' (algebraMap V' E' a)) ∧ IsLocalHom ψ' } := by
  let : Algebra V R := ψ.toAlgebra
  have hcomm : (algebraMap R K).comp ψ = (ι'.comp (algebraMap V' E')).comp (algebraMap V V') :=
    RingHom.ext fun x ↦ by
      change (ψ x : K) = ι' (algebraMap V' E' (algebraMap V V' x))
      rw [hψ_eq, ← hι', RingHom.comp_apply, ← IsScalarTower.algebraMap_apply V E E',
        IsScalarTower.algebraMap_apply V V' E']
  have hmem (a : V') : ι' (algebraMap V' E' a) ∈ R := by
    obtain ⟨p, hp_monic, hp_eval⟩ := Algebra.IsIntegral.isIntegral (R := V) a
    have h_int : IsIntegral R (ι' (algebraMap V' E' a)) := by
      refine ⟨p.map ψ, hp_monic.map ψ, ?_⟩
      rw [Polynomial.eval₂_map, hcomm]
      change p.eval₂ ((ι'.comp (algebraMap V' E')).comp (algebraMap V V'))
        ((ι'.comp (algebraMap V' E')) a) = 0
      rw [← Polynomial.hom_eval₂]
      exact (congrArg (ι'.comp (algebraMap V' E')) hp_eval).trans (map_zero _)
    exact (IsIntegrallyClosed.isIntegral_iff (R := R) (K := K)).mp h_int |>.choose_spec ▸
      SetLike.coe_mem _
  let ψ' : V' →+* R := (ι'.comp (algebraMap V' E')).codRestrict R.toSubring hmem
  refine ⟨ψ', fun _ ↦ rfl, ⟨fun a ha ↦ ?_⟩⟩
  by_contra hna
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible V
  have h_inj : Function.Injective (algebraMap V V') := fun x y hxy ↦
    (IsFractionRing.injective V E) ((algebraMap E E').injective <| by
      simpa only [← IsScalarTower.algebraMap_apply V E E', IsScalarTower.algebraMap_apply V V' E']
        using congrArg (algebraMap V' E') hxy)
  have hϖ'_nz : algebraMap V V' ϖ ≠ 0 := fun h0 ↦ hϖ.ne_zero (h_inj (by simpa using h0))
  obtain ⟨ϖ', hϖ'⟩ := IsDiscreteValuationRing.exists_irreducible V'
  obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible ha0 hϖ'
  have hk0 : k ≠ 0 := by
    rintro rfl; rw [pow_zero] at hu
    exact hna ⟨⟨a, u.val, hu, (mul_comm _ a).trans hu⟩, rfl⟩
  obtain ⟨m, u₀, hu₀⟩ := IsDiscreteValuationRing.associated_pow_irreducible hϖ'_nz hϖ'
  have hdvd : algebraMap V V' ϖ ^ k ∣ a ^ m := by
    refine ⟨u₀.val ^ k * u⁻¹.val ^ m, ?_⟩
    have h1 : ϖ' ^ (k * m) = a ^ m * u.val ^ m := by rw [pow_mul, ← hu, mul_pow]
    have h2 : (algebraMap V V' ϖ) ^ k * u₀.val ^ k = ϖ' ^ (k * m) := by
      rw [← mul_pow, hu₀, ← pow_mul, mul_comm m k]
    calc a ^ m = (a ^ m * u.val ^ m) * u⁻¹.val ^ m := by
          rw [mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one]
      _ = ((algebraMap V V' ϖ) ^ k * u₀.val ^ k) * u⁻¹.val ^ m := by rw [← h1, h2]
      _ = (algebraMap V V' ϖ) ^ k * (u₀.val ^ k * u⁻¹.val ^ m) := mul_assoc _ _ _
  have hunit_pow : IsUnit (ψ' (algebraMap V V' ϖ) ^ k) :=
    (map_pow ψ' _ k) ▸ isUnit_of_dvd_unit (map_dvd ψ' hdvd) (by rw [map_pow]; exact ha.pow m)
  have heq : ψ' (algebraMap V V' ϖ) = ψ ϖ := Subtype.ext <| by
    change ι' (algebraMap V' E' (algebraMap V V' ϖ)) = (ψ ϖ : K)
    exact (RingHom.congr_fun hcomm ϖ).symm
  exact hϖ.not_isUnit (isUnit_of_map_unit ψ ϖ (heq ▸ (isUnit_pow_iff hk0).mp hunit_pow))

/-- A valuation subring of an algebraically closed field is strictly henselian. -/
theorem isStrictlyHenselianLocalRing_valuationSubring (K : Type*) [Field K] [IsAlgClosed K]
    (R : ValuationSubring K) : TauCeti.IsStrictlyHenselianLocalRing R :=
  TauCeti.ValuationRing.isStrictlyHenselianLocalRing R K

/-- The residue field of a valuation subring of an algebraically closed field is algebraically
closed. -/
theorem isAlgClosed_residueField_valuationSubring (K : Type*) [Field K] [IsAlgClosed K]
    (R : ValuationSubring K) : IsAlgClosed (IsLocalRing.ResidueField R) :=
  TauCeti.ValuationRing.isAlgClosed_residueField R K

/-- Any field-base change of an abelian scheme is an `AbelianVariety`, hence `IsIntegral`,
`Smooth`, and `IsProper`. -/
def abelianVarietyOfBaseChange {S : Scheme.{0}} (𝒜 : AbelianScheme S) {k : Type} [Field k]
    (f : Spec (.of k) ⟶ S) : AbelianVariety k :=
  (𝒜.baseChange f).toAbelianVariety

/-- Points of `𝒜` over `f : T ⟶ S` identify multiplicatively with points of `𝒜.baseChange f`. -/
def baseChangePointsMulEquiv {S T : Scheme.{0}} (𝒜 : AbelianScheme S) (f : T ⟶ S) :
    (Over.mk f ⟶ 𝒜.toOver) ≃* (𝟙_ (Over T) ⟶ (𝒜.baseChange f).toOver) :=
  let e : Over.mk f ≅ (Over.map f).obj (𝟙_ (Over T)) :=
    Over.isoMk (Iso.refl T) (by simp [Over.tensorUnit_hom])
  let φ := baseChangePointMulEquiv f (Grp.mk 𝒜.toOver) (𝟙_ (Over T))
  { toFun := fun P ↦ φ.symm (e.inv ≫ P)
    invFun := fun Q ↦ e.hom ≫ φ Q
    left_inv := fun P ↦ by
      change e.hom ≫ φ (φ.symm (e.inv ≫ P)) = P
      rw [φ.apply_symm_apply, ← Category.assoc, e.hom_inv_id, Category.id_comp]
    right_inv := fun Q ↦ by
      change φ.symm (e.inv ≫ e.hom ≫ φ Q) = Q
      exact (congrArg φ.symm (by rw [← Category.assoc, e.inv_hom_id, Category.id_comp])).trans
        (φ.symm_apply_apply Q)
    map_mul' := fun P Q ↦ (congrArg φ.symm (MonObj.comp_mul e.inv P Q)).trans (φ.symm.map_mul _ _) }

end Lib.AlgebraicGeometry.AbelianScheme
