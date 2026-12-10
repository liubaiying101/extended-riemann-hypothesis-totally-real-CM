module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
import Lib.HilbertModularForms.Silliman.ConstTerm.FiniteFreeStalkOfBasis
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.Henselian.FiniteDecomposition

/-!
# Local Tensor-Product Factorization Over DVRs

Commutative algebra establishing the local stalk tensor-product factorization in both residue
characteristics:

1. `isLocalRing_of_finite_quotient_local` & `isLocalRing_tensorProduct_of_residueField_surj`:
   if `Λ → A` is a local homomorphism of local rings with `Λ → κ(A)` surjective and `B` is a
   finite local `Λ`-algebra, then `A ⊗[Λ] B` is a local ring.
2. `algEquiv_factor_of_isLocalization_pi`: localizing a finite product `T ≃ₐ[A] ∏ j, F j` of
   finite local `A`-algebras at a prime lying over `𝔪_A` selects a single factor `F j₀ ≃ₐ[A] A'`.
3. `exists_henselian_factor_tensorModel` (char `p`) and `exists_generic_factor_tensorModel`
   (char `0`): produce a finite free `O`-order `B`, `π : R' →ₐ[O] B`, and `A ⊗[O] B ≃ₐ[A] A'`
   compatible with `A ⊗[O] R' →ₐ[A] A'`.
-/

@[expose] public section

noncomputable section

open IsLocalRing
open scoped TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section LocalTensorProduct

/-- A finite algebra `T` over a local ring `A` whose closed fibre `T ⧸ 𝔪_A T` is local is local. -/
theorem isLocalRing_of_finite_quotient_local {A T : Type*} [CommRing A] [IsLocalRing A]
    [CommRing T] [Algebra A T] [Module.Finite A T]
    (hloc : IsLocalRing (T ⧸ (maximalIdeal A).map (algebraMap A T))) : IsLocalRing T := by
  let I : Ideal T := (maximalIdeal A).map (algebraMap A T)
  have : Nontrivial (T ⧸ I) := inferInstance
  have : Nontrivial T := (Ideal.Quotient.mk I).domain_nontrivial
  have hle (M : Ideal T) (hM : M.IsMaximal) : I ≤ M :=
    Ideal.map_le_iff_le_comap.mpr (IsLocalRing.eq_maximalIdeal
      (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap A T)
        (fun x ↦ Algebra.IsIntegral.isIntegral x) M)).ge
  have hrecover (M : Ideal T) (hM : M.IsMaximal) :
      (M.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = M := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
    change M ⊔ RingHom.ker (Ideal.Quotient.mk I) = M
    rw [Ideal.mk_ker, sup_eq_left.mpr (hle M hM)]
  have hmap_max (M : Ideal T) (hM : M.IsMaximal) : (M.map (Ideal.Quotient.mk I)).IsMaximal := by
    refine Ideal.isMaximal_iff.mpr ⟨fun h1 ↦ hM.ne_top ?_, fun J x hMJ hxM hxJ ↦ ?_⟩
    · have h1' : (1 : T) ∈ (M.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) := h1
      rw [hrecover M hM] at h1'; exact Ideal.eq_top_of_isUnit_mem M h1' isUnit_one
    · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hyM : y ∉ M := fun hy ↦ hxM (Ideal.mem_map_of_mem _ hy)
      have htop : Ideal.span {y} ⊔ M = ⊤ := by
        by_contra hne
        exact hyM ((hM.eq_of_le hne le_sup_right) ▸ Ideal.mem_sup_left (Ideal.subset_span rfl))
      obtain ⟨u, hu, m, hm, hum⟩ :=
        Submodule.mem_sup.mp (show (1 : T) ∈ Ideal.span {y} ⊔ M from htop ▸ trivial)
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hu
      have hmk := congrArg (Ideal.Quotient.mk I) hum
      rw [map_add, map_mul, map_one] at hmk; rw [← hmk]
      exact J.add_mem (J.mul_mem_right _ hxJ) (hMJ (Ideal.mem_map_of_mem _ hm))
  obtain ⟨M₀, hM₀⟩ := Ideal.exists_maximal T
  refine IsLocalRing.of_unique_max_ideal ⟨M₀, hM₀, fun M hM ↦ ?_⟩
  rw [← hrecover M hM, ← hrecover M₀ hM₀,
    (IsLocalRing.eq_maximalIdeal (hmap_max M hM)).trans
      (IsLocalRing.eq_maximalIdeal (hmap_max M₀ hM₀)).symm]

/-- If `Λ → A` is a local homomorphism of local rings with `Λ → κ(A)` surjective and `B` is a
finite local `Λ`-algebra, then `A ⊗[Λ] B` is a local ring. -/
theorem isLocalRing_tensorProduct_of_residueField_surj {Λ A B : Type*}
    [CommRing Λ] [IsLocalRing Λ] [CommRing A] [IsLocalRing A] [Algebra Λ A]
    [IsLocalHom (algebraMap Λ A)]
    (hsurj : Function.Surjective ((Ideal.Quotient.mk (maximalIdeal A)).comp (algebraMap Λ A)))
    [CommRing B] [IsLocalRing B] [Algebra Λ B] [Module.Finite Λ B] :
    IsLocalRing (A ⊗[Λ] B) := by
  refine isLocalRing_of_finite_quotient_local (A := A) (T := A ⊗[Λ] B) ?_
  let e1 : (A ⧸ maximalIdeal A) ⊗[Λ] B ≃ₐ[Λ]
      (A ⊗[Λ] B) ⧸ (maximalIdeal A).map (algebraMap A (A ⊗[Λ] B)) :=
    Algebra.TensorProduct.quotientTensorEquiv (R := Λ) Λ B A (maximalIdeal A)
  let φ : Λ →ₐ[Λ] A ⧸ maximalIdeal A :=
    (Ideal.Quotient.mkₐ Λ (maximalIdeal A)).comp (IsScalarTower.toAlgHom Λ Λ A)
  have hker : RingHom.ker φ.toRingHom = maximalIdeal Λ := by
    ext x
    simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, φ,
      AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem, mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff]
  let eRes : (Λ ⧸ maximalIdeal Λ) ≃ₐ[Λ] (A ⧸ maximalIdeal A) :=
    (Ideal.quotientEquivAlgOfEq Λ hker.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective (f := φ) hsurj)
  let e2 : (Λ ⧸ maximalIdeal Λ) ⊗[Λ] B ≃ₐ[Λ] B ⧸ (maximalIdeal Λ).map (algebraMap Λ B) :=
    (Algebra.TensorProduct.quotientTensorEquiv (R := Λ) Λ B Λ (maximalIdeal Λ)).trans
      (Ideal.quotientEquivAlg _ _ (Algebra.TensorProduct.lid Λ B) (by
        rw [Ideal.map_map]; congr 1; ext c; simp [Algebra.algebraMap_eq_smul_one]))
  have hneTop : (maximalIdeal Λ).map (algebraMap Λ B) ≠ ⊤ :=
    ne_top_of_le_ne_top (maximalIdeal.isMaximal B).ne_top map_maximalIdeal_le_of_finite
  have : Nontrivial (B ⧸ (maximalIdeal Λ).map (algebraMap Λ B)) :=
    Ideal.Quotient.nontrivial_iff.mpr hneTop
  have hlocQ : IsLocalRing (B ⧸ (maximalIdeal Λ).map (algebraMap Λ B)) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  exact (e2.symm.trans ((Algebra.TensorProduct.congr eRes AlgEquiv.refl).trans e1)).toRingEquiv.isLocalRing

end LocalTensorProduct

section ProductFactor

/-- Localizing a finite product `T ≃ₐ[A] ∀ j, F j` of finite local `A`-algebras at a prime lying
over `𝔪_A` selects a unique factor `F j₀ ≃ₐ[A] A'`. -/
theorem algEquiv_factor_of_isLocalization_pi {A T A' : Type*} [CommRing A] [IsLocalRing A]
    [CommRing T] [Algebra A T] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : ι → Type*} [∀ j, CommRing (F j)] [∀ j, Algebra A (F j)]
    [∀ j, IsLocalRing (F j)] [∀ j, Module.Finite A (F j)]
    (e : T ≃ₐ[A] ∀ j, F j) [CommRing A'] [IsLocalRing A'] [Algebra A A']
    [IsLocalHom (algebraMap A A')] (τ : T →ₐ[A] A')
    (hLoc : letI : Algebra T A' := τ.toRingHom.toAlgebra
      IsLocalization.AtPrime A' ((maximalIdeal A').comap τ.toRingHom)) :
    ∃ (j₀ : ι) (φ : F j₀ ≃ₐ[A] A'), ∀ t : T, φ (e t j₀) = τ t := by
  let _ : Algebra T A' := τ.toRingHom.toAlgebra
  let P : Ideal T := (maximalIdeal A').comap τ.toRingHom
  let P' : Ideal (∀ j, F j) := P.comap e.symm.toRingHom
  have hP'_prime : P'.IsPrime := Ideal.IsPrime.comap _
  have hsum : (∑ j : ι, (Pi.single j (1 : F j) : ∀ i, F i)) = 1 := by
    ext i; simp [Finset.sum_apply]
  have hex : ∃ j₀ : ι, (Pi.single j₀ (1 : F j₀) : ∀ i, F i) ∉ P' := by
    by_contra hall
    push Not at hall
    exact hP'_prime.ne_top (Ideal.eq_top_of_isUnit_mem P'
      (hsum ▸ P'.sum_mem fun j _ ↦ hall j) isUnit_one)
  obtain ⟨j₀, hj₀⟩ := hex
  let idem : ∀ i, F i := Pi.single j₀ 1
  let Q : Ideal (F j₀) := P'.map (Pi.evalRingHom F j₀)
  have hmemP' (f : ∀ i, F i) : f ∈ P' ↔ f j₀ ∈ Q := by
    refine ⟨fun hf ↦ Ideal.mem_map_of_mem _ hf, fun hQ ↦ ?_⟩
    obtain ⟨g, hg, hgj⟩ : ∃ g ∈ P', g j₀ = f j₀ := by
      rw [Ideal.mem_map_iff_of_surjective _ (Function.surjective_eval j₀)] at hQ; exact hQ
    have hmul : f * idem = g * idem := by
      ext i; by_cases hi : i = j₀ <;>
        [ (subst hi; simp [idem, hgj]) ; simp [idem, Pi.single_eq_of_ne hi] ]
    exact (hP'_prime.mem_or_mem (hmul ▸ P'.mul_mem_right idem hg)).resolve_right hj₀
  have hQ_prime : Q.IsPrime := by
    refine ⟨fun htop ↦ hP'_prime.ne_top ?_, fun {x y} hxy ↦ ?_⟩
    · exact Ideal.eq_top_of_isUnit_mem P' ((hmemP' 1).mpr (htop ▸ trivial)) isUnit_one
    · have h1 : (Pi.single j₀ (x * y) : ∀ i, F i) ∈ P' := (hmemP' _).mpr (by simpa using hxy)
      have h2 : (Pi.single j₀ x : ∀ i, F i) * Pi.single j₀ y ∈ P' := by
        convert h1 using 1; ext i; by_cases hi : i = j₀ <;> [ (subst hi; simp) ; simp [Pi.single_eq_of_ne hi] ]
      rcases hP'_prime.mem_or_mem h2 with hx | hy
      · exact Or.inl (by simpa using (hmemP' _).mp hx)
      · exact Or.inr (by simpa using (hmemP' _).mp hy)
  have hQ_comap : Q.comap (algebraMap A (F j₀)) = maximalIdeal A := by
    ext a; simp only [Ideal.mem_comap]
    have ha : algebraMap A (F j₀) a = (algebraMap A (∀ i, F i) a) j₀ := rfl
    rw [ha, ← hmemP']
    show e.symm (algebraMap A (∀ i, F i) a) ∈ P ↔ a ∈ maximalIdeal A
    rw [e.symm.commutes]
    change τ (algebraMap A T a) ∈ maximalIdeal A' ↔ a ∈ maximalIdeal A
    rw [AlgHom.commutes, mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff,
      isUnit_map_iff]
  have hQ_max : Q.IsMaximal :=
    Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (algebraMap A (F j₀))
      (fun x ↦ Algebra.IsIntegral.isIntegral x) Q (hQ_comap ▸ maximalIdeal.isMaximal A)
  have hQ_eq : Q = maximalIdeal (F j₀) := IsLocalRing.eq_maximalIdeal hQ_max
  have hunit_iff (t : T) : t ∈ P.primeCompl ↔ IsUnit (e t j₀) := by
    change t ∉ P ↔ IsUnit (e t j₀)
    have h1 : t ∈ P ↔ e t ∈ P' := by
      show t ∈ P ↔ e.symm (e t) ∈ P; rw [e.symm_apply_apply]
    rw [h1, hmemP', hQ_eq, notMem_maximalIdeal]
  have hidem_unit : IsUnit (τ (e.symm idem)) :=
    IsLocalization.map_units A' (⟨e.symm idem, by
      rw [hunit_iff, e.apply_symm_apply]; simp [idem]⟩ : P.primeCompl)
  have hidem_sq : τ (e.symm idem) * τ (e.symm idem) = τ (e.symm idem) := by
    rw [← map_mul, ← map_mul]; congr 2; ext i; by_cases hi : i = j₀ <;>
      [ (subst hi; simp [idem]) ; simp [idem, Pi.single_eq_of_ne hi] ]
  have hidem_one : τ (e.symm idem) = 1 := by
    obtain ⟨u, hu⟩ := hidem_unit; rw [← hu]
    exact u.isUnit.mul_left_cancel ((hu ▸ hidem_sq).trans (mul_one _).symm)
  let φ₀ : F j₀ →ₐ[A] A' :=
    { toFun := fun x ↦ τ (e.symm (Pi.single j₀ x)), map_one' := hidem_one, map_zero' := by simp
      map_mul' := fun x y ↦ by
        rw [← map_mul, ← map_mul]; congr 2; ext i; by_cases hi : i = j₀ <;>
          [ (subst hi; simp) ; simp [Pi.single_eq_of_ne hi] ]
      map_add' := fun x y ↦ by rw [← map_add, ← map_add, Pi.single_add]
      commutes' := fun a ↦ by
        have hmul : algebraMap A (∀ i, F i) a * idem = Pi.single j₀ (algebraMap A (F j₀) a) := by
          ext i; by_cases hi : i = j₀ <;>
            [ (subst hi; simp [idem]) ; simp [idem, Pi.single_eq_of_ne hi] ]
        rw [← hmul, map_mul, map_mul, hidem_one, mul_one, e.symm.commutes, AlgHom.commutes] }
  have hcompat (t : T) : φ₀ (e t j₀) = τ t := by
    have hmul : e t * idem = Pi.single j₀ (e t j₀) := by
      ext i; by_cases hi : i = j₀ <;>
        [ (subst hi; simp [idem]) ; simp [idem, Pi.single_eq_of_ne hi] ]
    change τ (e.symm (Pi.single j₀ (e t j₀))) = τ t
    rw [← hmul, map_mul, map_mul, e.symm_apply_apply, hidem_one, mul_one]
  have hbij : Function.Bijective φ₀ := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      have h0 : τ (e.symm (Pi.single j₀ (x - y))) = τ 0 := by
        rw [map_zero]; change φ₀ (x - y) = 0; rw [map_sub, hxy, sub_self]
      obtain ⟨⟨u, hu⟩, hux⟩ := IsLocalization.exists_of_eq (M := P.primeCompl) h0
      rw [mul_zero] at hux
      have hcomp := congrArg (fun z ↦ e z j₀) hux
      simp only [map_mul, e.apply_symm_apply, map_zero, Pi.mul_apply, Pi.zero_apply,
        Pi.single_eq_same] at hcomp
      exact sub_eq_zero.mp (((hunit_iff u).mp hu).mul_right_eq_zero.mp hcomp)
    · intro z
      obtain ⟨⟨t, u⟩, htu⟩ := IsLocalization.surj P.primeCompl z
      obtain ⟨w, hw⟩ := (hunit_iff u.1).mp u.2
      refine ⟨e t j₀ * (w⁻¹ : (F j₀)ˣ), ?_⟩
      have htu' : z * τ u.1 = τ t := htu
      have hmul : φ₀ (e t j₀ * (w⁻¹ : (F j₀)ˣ)) * τ u.1 = z * τ u.1 := by
        rw [← hcompat u.1, ← hw, ← map_mul, mul_assoc, Units.inv_mul, mul_one, hcompat t, ← htu',
          hw, hcompat u.1]
      exact (IsLocalization.map_units A' u).mul_right_cancel hmul
  exact ⟨j₀, AlgEquiv.ofBijective φ₀ hbij, hcompat⟩

end ProductFactor

section DVRModels

/-- **Char `p` stalk tensor model:** over a Henselian DVR `O` with `O → κ(A)` surjective, a
finite free `O`-algebra `R'` yields a finite free `O`-algebra `B`, `π : R' →ₐ[O] B`, and
`A ⊗[O] B ≃ₐ[A] A'` compatible with `τ : A ⊗[O] R' →ₐ[A] A'`. -/
theorem exists_henselian_factor_tensorModel {O R' A A' : Type}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [HenselianLocalRing O]
    [CommRing R'] [Algebra O R'] [Module.Finite O R'] [Module.Free O R']
    [CommRing A] [IsLocalRing A] [Algebra O A] [IsLocalHom (algebraMap O A)]
    (hsurj : Function.Surjective ((Ideal.Quotient.mk (maximalIdeal A)).comp (algebraMap O A)))
    [CommRing A'] [IsLocalRing A'] [Algebra A A'] [IsLocalHom (algebraMap A A')]
    (τ : A ⊗[O] R' →ₐ[A] A')
    (hLoc : letI : Algebra (A ⊗[O] R') A' := τ.toRingHom.toAlgebra
      IsLocalization.AtPrime A' ((maximalIdeal A').comap τ.toRingHom)) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra O B) (_ : Module.Finite O B) (_ : Module.Free O B)
      (π : R' →ₐ[O] B) (e : A ⊗[O] B ≃ₐ[A] A'),
      ∀ (a : A) (r : R'), e (a ⊗ₜ[O] π r) = τ (a ⊗ₜ[O] r) := by
  classical
  obtain ⟨ι, hFin, J, hHens, ⟨ePi⟩⟩ :=
    TauCeti.HenselianLocalRing.exists_algEquiv_pi_henselianLocalRing (R := O) R'
  let _ : Fintype ι := Fintype.ofFinite ι
  let B (j : ι) := R' ⧸ J j
  have (j : ι) : IsLocalRing (B j) := (hHens j).toIsLocalRing
  have (j : ι) : Module.Finite O (B j) := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ O (J j)).toLinearMap Ideal.Quotient.mk_surjective
  have (j : ι) : IsLocalRing (A ⊗[O] B j) :=
    isLocalRing_tensorProduct_of_residueField_surj hsurj
  let eT : A ⊗[O] R' ≃ₐ[A] ∀ j, A ⊗[O] B j :=
    (Algebra.TensorProduct.congr AlgEquiv.refl ePi).trans (Algebra.TensorProduct.piRight O A A B)
  obtain ⟨j₀, φ, hφ⟩ := algEquiv_factor_of_isLocalization_pi eT τ hLoc
  have : Module.IsTorsionFree O (B j₀) := by
    have : Module.IsTorsionFree O R' := inferInstance
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro c x hcx
    by_contra hx; push Not at hx
    have hsmul : c • ePi.symm (Pi.single j₀ x) = 0 := by
      apply ePi.injective; rw [map_smul, map_zero, ePi.apply_symm_apply]
      ext j; by_cases hj : j = j₀ <;> [ (subst hj; simpa using hcx) ; simp [Pi.single_eq_of_ne hj] ]
    rcases smul_eq_zero.mp hsmul with hc0 | hx0
    · exact hx.1 hc0
    · have h0 := congrArg (fun z ↦ ePi z j₀) hx0
      simp only [ePi.apply_symm_apply, map_zero, Pi.single_eq_same, Pi.zero_apply] at h0
      exact hx.2 h0
  have : Module.Free O (B j₀) := Module.free_of_finite_type_torsion_free'
  exact ⟨B j₀, inferInstance, inferInstance, inferInstance, inferInstance,
    (Pi.evalAlgHom O B j₀).comp ePi.toAlgHom, φ, fun a r ↦ hφ (a ⊗ₜ[O] r)⟩

/-- Helper: every element of `FractionRing O ⊗[O] B` clears denominators to `1 ⊗ₜ b`. -/
private theorem exists_smul_eq_one_tmul {O B : Type*} [CommRing O] [IsDomain O]
    [CommRing B] [Algebra O B] (x : FractionRing O ⊗[O] B) :
    ∃ (d : nonZeroDivisors O) (b : B), algebraMap O (FractionRing O) d • x = 1 ⊗ₜ[O] b := by
  induction x using TensorProduct.inductionOn with
  | tmul k b =>
    obtain ⟨⟨a, d⟩, hkd⟩ := IsLocalization.surj (nonZeroDivisors O) k
    refine ⟨d, a • b, ?_⟩
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_comm, hkd,
      Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  | add x₁ x₂ hx₁ hx₂ =>
    obtain ⟨d₁, b₁, h₁⟩ := hx₁; obtain ⟨d₂, b₂, h₂⟩ := hx₂
    refine ⟨d₁ * d₂, (d₂ : O) • b₁ + (d₁ : O) • b₂, ?_⟩
    rw [Submonoid.coe_mul, map_mul, smul_add, mul_comm (algebraMap O _ d₁), mul_smul, h₁,
      mul_comm (algebraMap O _ d₂), mul_smul, h₂, TensorProduct.tmul_add,
      TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul,
      mul_one, mul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul,
      Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

/-- **Char `0` stalk tensor model:** over a DVR `O` with `K := FractionRing O`,
`IsReduced (K ⊗[O] R')`, and `K → κ(A)` surjective, taking `B` to be the image `O`-order of `R'`
in the selected field factor of `K ⊗[O] R'` yields `A ⊗[O] B ≃ₐ[A] A'`. -/
theorem exists_generic_factor_tensorModel {O R' A A' : Type}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CommRing R'] [Algebra O R'] [Module.Finite O R'] [Module.Free O R']
    [IsReduced (FractionRing O ⊗[O] R')]
    [CommRing A] [IsLocalRing A] [Algebra O A] [Algebra (FractionRing O) A]
    [IsScalarTower O (FractionRing O) A]
    (hsurjK : Function.Surjective
      ((Ideal.Quotient.mk (maximalIdeal A)).comp (algebraMap (FractionRing O) A)))
    [CommRing A'] [IsLocalRing A'] [Algebra A A'] [IsLocalHom (algebraMap A A')]
    (τ : A ⊗[O] R' →ₐ[A] A')
    (hLoc : letI : Algebra (A ⊗[O] R') A' := τ.toRingHom.toAlgebra
      IsLocalization.AtPrime A' ((maximalIdeal A').comap τ.toRingHom)) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra O B) (_ : Module.Finite O B) (_ : Module.Free O B)
      (π : R' →ₐ[O] B) (e : A ⊗[O] B ≃ₐ[A] A'),
      ∀ (a : A) (r : R'), e (a ⊗ₜ[O] π r) = τ (a ⊗ₜ[O] r) := by
  classical
  let K := FractionRing O; have : Module.Finite K (K ⊗[O] R') := inferInstance
  have : IsArtinianRing (K ⊗[O] R') := IsArtinianRing.of_finite K (K ⊗[O] R')
  let ι := MaximalSpectrum (K ⊗[O] R'); let _ : Fintype ι := Fintype.ofFinite ι
  let L (j : ι) := (K ⊗[O] R') ⧸ j.asIdeal; let _ (j : ι) : Field (L j) := Ideal.Quotient.field j.asIdeal
  let ePiK : (K ⊗[O] R') ≃ₐ[K] ∀ j : ι, L j := (IsArtinianRing.equivPi (K ⊗[O] R')).restrictScalars K
  let πL (j : ι) : R' →ₐ[O] L j :=
    ((Ideal.Quotient.mkₐ K j.asIdeal).restrictScalars O).comp
      (Algebra.TensorProduct.includeRight (R := O) (A := K) (B := R'))
  let B (j : ι) : Subalgebra O (L j) := (πL j).range; let πB (j : ι) : R' →ₐ[O] B j := (πL j).rangeRestrict
  have (j : ι) : Module.Finite O (B j) := Module.Finite.of_surjective
    (πB j).toLinearMap (πL j).rangeRestrict_surjective
  have (j : ι) : Module.IsTorsionFree O (B j) := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro c x hcx
    have hval : algebraMap K (L j) (algebraMap O K c) * (x : L j) = 0 := by
      have h := congrArg Subtype.val hcx
      rw [Subalgebra.coe_smul, Subalgebra.coe_zero, Algebra.smul_def,
        IsScalarTower.algebraMap_apply O K (L j) c] at h
      exact h
    rcases mul_eq_zero.mp hval with hc0 | hx0
    · left; exact (IsFractionRing.injective O K)
        (((map_eq_zero (algebraMap K (L j))).mp hc0).trans (map_zero _).symm)
    · right; exact Subtype.ext hx0
  have (j : ι) : Module.Free O (B j) := Module.free_of_finite_type_torsion_free'
  let μHom (j : ι) : K ⊗[O] B j →ₐ[K] L j :=
    Algebra.TensorProduct.lift (Algebra.ofId K (L j)) (B j).val (fun _ _ ↦ Commute.all _ _)
  have hμBij (j : ι) : Function.Bijective (μHom j) := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      have h0 : μHom j (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      obtain ⟨d, b, hdb⟩ := exists_smul_eq_one_tmul (x - y)
      have hb0 : (b : L j) = 0 := by
        have := congrArg (algebraMap O K d • ·) h0
        rw [smul_zero, ← map_smul, hdb] at this
        simpa [μHom] using this
      rw [show b = 0 from Subtype.ext hb0, TensorProduct.tmul_zero] at hdb
      have hdne : algebraMap O K d ≠ 0 :=
        (map_ne_zero_iff (algebraMap O K) (IsFractionRing.injective O K)).mpr
          (nonZeroDivisors.ne_zero d.2)
      exact sub_eq_zero.mp ((smul_eq_zero.mp hdb).resolve_left hdne)
    · intro y
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
      induction z using TensorProduct.inductionOn with
      | tmul k r =>
        refine ⟨k ⊗ₜ[O] πB j r, ?_⟩
        simp only [μHom, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, Subalgebra.coe_val]
        change algebraMap K (L j) k * Ideal.Quotient.mk j.asIdeal (1 ⊗ₜ[O] r) =
          Ideal.Quotient.mk j.asIdeal (k ⊗ₜ[O] r)
        rw [← Ideal.Quotient.mkₐ_eq_mk K, ← Algebra.smul_def, ← map_smul,
          TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      | add z₁ z₂ h₁ h₂ =>
        obtain ⟨u₁, hu₁⟩ := h₁; obtain ⟨u₂, hu₂⟩ := h₂
        exact ⟨u₁ + u₂, by rw [map_add, hu₁, hu₂, map_add]⟩
  let μ (j : ι) : K ⊗[O] B j ≃ₐ[K] L j := AlgEquiv.ofBijective (μHom j) (hμBij j)
  let eAB (j : ι) : A ⊗[K] L j ≃ₐ[A] A ⊗[O] B j :=
    (Algebra.TensorProduct.congr AlgEquiv.refl (μ j).symm).trans
      (Algebra.TensorProduct.cancelBaseChange O K A A (B j))
  have (j : ι) : IsLocalRing (A ⊗[K] L j) := isLocalRing_tensorProduct_of_residueField_surj hsurjK
  have (j : ι) : IsLocalRing (A ⊗[O] B j) := (eAB j).toRingEquiv.isLocalRing
  let eT : A ⊗[O] R' ≃ₐ[A] ∀ j, A ⊗[O] B j :=
    (Algebra.TensorProduct.cancelBaseChange O K A A R').symm.trans <|
      (Algebra.TensorProduct.congr AlgEquiv.refl ePiK).trans <|
        (Algebra.TensorProduct.piRight K A A L).trans (AlgEquiv.piCongrRight eAB)
  obtain ⟨j₀, φ, hφ⟩ := algEquiv_factor_of_isLocalization_pi eT τ hLoc
  refine ⟨B j₀, inferInstance, inferInstance, inferInstance, inferInstance, πB j₀, φ, fun a r ↦ ?_⟩
  rw [← hφ (a ⊗ₜ[O] r)]; congr 1
  have h1 : (Algebra.TensorProduct.cancelBaseChange O K A A R').symm (a ⊗ₜ[O] r) =
      a ⊗ₜ[K] (1 ⊗ₜ[O] r) := by
    apply (Algebra.TensorProduct.cancelBaseChange O K A A R').injective; simp
  have h2 : (μ j₀).symm (πL j₀ r) = 1 ⊗ₜ[O] πB j₀ r := by
    apply (μ j₀).injective; simp [μ, μHom, πB]
  have hstep : eT (a ⊗ₜ[O] r) j₀ = a ⊗ₜ[O] πB j₀ r := by
    change eAB j₀ ((Algebra.TensorProduct.piRight K A A L)
      ((Algebra.TensorProduct.congr AlgEquiv.refl ePiK)
        ((Algebra.TensorProduct.cancelBaseChange O K A A R').symm (a ⊗ₜ[O] r))) j₀) = _
    rw [h1]
    change eAB j₀ (a ⊗ₜ[K] πL j₀ r) = _
    change (Algebra.TensorProduct.cancelBaseChange O K A A (B j₀)) (a ⊗ₜ[K] (μ j₀).symm (πL j₀ r)) = _
    rw [h2, Algebra.TensorProduct.cancelBaseChange_tmul, one_smul]
  exact hstep.symm

end DVRModels

end Lib.HilbertModularForms.Silliman.ConstTerm
