module

public import Lib.BrumerStark.Core.Defs
import Lib.Adelic.Adeles.Basic
import Mathlib.Tactic.Lemma

/-!
# Extension of ideals on `T`-smoothed ray class groups in a tower

* `rayClassExtTower F H K T : Cl^T(K) →* Cl^T(H)` for `F ⊆ K ⊆ H` (extension of ideals) and its
  `Gal(H/F)`-equivariance `rayClassAutT_rayClassExtTower`.
* `cmConjAut_notMem_isPGroup`: complex conjugation lies in no `ℓ`-subgroup for odd `ℓ`.
-/

@[expose] public section

noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct nonZeroDivisors
  IsMulCommutative

namespace Lib.BrumerStark.ClassNumber

section RayClassExt

variable {ℓ : ℕ} [Fact ℓ.Prime]
  (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]

section NumberTheoryHelpers

lemma cmConjAut_notMem_isPGroup
    (hℓ_odd : ℓ ≠ 2) (I : Subgroup (H ≃ₐ[F] H)) (hI_ell : IsPGroup ℓ I) :
    cmConjAut F H ∉ I := by
  intro hmem
  have hsq : (cmConjAut F H) ^ 2 = 1 := by
    obtain ⟨φ⟩ := (inferInstance : Nonempty (H →+* ℂ))
    ext x
    apply φ.injective
    change φ (cmConjAut F H (cmConjAut F H x)) = φ x
    erw [NumberField.IsCMField.complexEmbedding_complexConj,
      NumberField.IsCMField.complexEmbedding_complexConj]
    exact Complex.conj_conj (φ x)
  have hne : cmConjAut F H ≠ 1 := fun h => by
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace H))
    exact (InfinitePlace.isComplex_iff.mp (NumberField.IsTotallyComplex.isComplex w))
      (NumberField.ComplexEmbedding.isReal_iff.mpr (RingHom.ext fun x => by
        change (starRingEnd ℂ) (w.embedding x) = w.embedding x
        rw [← NumberField.IsCMField.complexEmbedding_complexConj H w.embedding x]
        exact congrArg w.embedding (congrArg (fun σ : H ≃ₐ[F] H => σ x) h)))
  obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp hI_ell) ⟨cmConjAut F H, hmem⟩
  rw [← Subgroup.orderOf_coe] at hk
  have hdvd : ℓ ^ k ∣ 2 := hk ▸ orderOf_dvd_of_pow_eq_one hsq
  rcases k with _ | k
  · rw [pow_zero] at hk
    exact hne (orderOf_eq_one_iff.mp hk)
  · have h2 : ℓ ∣ 2 := dvd_trans (dvd_pow_self ℓ (Nat.succ_ne_zero k)) hdvd
    exact hℓ_odd (((Nat.dvd_prime Nat.prime_two).mp h2).resolve_left
      (Fact.out : ℓ.Prime).one_lt.ne')

omit [NumberField.IsTotallyReal F] [NumberField.IsCMField H] [IsAbelianGalois F H] in
lemma rayIdealT_tower_eq_map (K : Type) [Field K] [NumberField K]
    [Algebra F K] [Algebra K H] [IsScalarTower F K H]
    (T : Finset (HeightOneSpectrum (𝓞 F))) :
    (smoothingModulusT F H T).finitePart =
      (smoothingModulusT F K T).finitePart.map (algebraMap (𝓞 K) (𝓞 H)) := by
  classical
  change rayIdealT F H T = (rayIdealT F K T).map (algebraMap (𝓞 K) (𝓞 H))
  simp only [rayIdealT]
  induction T using Finset.induction_on with
  | empty => simp [Ideal.one_eq_top, Ideal.map_top]
  | insert v s hv ih =>
    rw [Finset.prod_insert hv, Finset.prod_insert hv, Ideal.map_mul, ← ih]
    congr 1
    rw [rayIdeal, rayIdeal, Ideal.map_map]
    congr 1
    exact RingHom.ext fun x => RingOfIntegers.ext (IsScalarTower.algebraMap_apply F K H (x : F))

def mapIntegralIdealsExt (K : Type) [Field K] [NumberField K]
    [Algebra F K] [Algebra K H] [IsScalarTower F K H]
    (T : Finset (HeightOneSpectrum (𝓞 F))) :
    integralIdealsPrimeTo (smoothingModulusT F K T) →*
      integralIdealsPrimeTo (smoothingModulusT F H T) where
  toFun J :=
    ⟨J.1.map (algebraMap (𝓞 K) (𝓞 H)), by
      rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff_sup_eq_top]
      obtain ⟨hJ_ne, hJ_sup⟩ :=
        Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp J.2)
      refine ⟨mt (Ideal.map_eq_bot_iff_of_injective
        (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 H))).mp hJ_ne, ?_⟩
      rw [rayIdealT_tower_eq_map F H K T, ← Ideal.map_sup, hJ_sup, Ideal.map_top]⟩
  map_one' := Subtype.ext (by simp [Ideal.one_eq_top, Ideal.map_top])
  map_mul' _ _ := Subtype.ext (Ideal.map_mul _ _ _)

def rayClassExtTower (K : Type) [Field K] [NumberField K]
    [Algebra F K] [Algebra K H] [IsScalarTower F K H]
    (T : Finset (HeightOneSpectrum (𝓞 F))) :
    RayClassGroup (smoothingModulusT F K T) →* RayClassGroup (smoothingModulusT F H T) :=
  let 𝔪H := smoothingModulusT F H T
  idealClassLift ((idealClass 𝔪H).comp (mapIntegralIdealsExt F H K T)) fun J hJ => by
    obtain ⟨α, hα1, -, hspan⟩ := (idealClass_eq_one_iff_exists_generator J).mp hJ
    rw [MonoidHom.comp_apply, idealClass_eq_one_iff_exists_generator]
    refine ⟨algebraMap (𝓞 K) (𝓞 H) α, ?_, fun w hw => by simp [𝔪H, smoothingModulusT] at hw, ?_⟩
    · rw [← map_one (algebraMap (𝓞 K) (𝓞 H)), ← map_sub, rayIdealT_tower_eq_map F H K T]
      exact Ideal.mem_map_of_mem (algebraMap (𝓞 K) (𝓞 H)) hα1
    · change J.1.map (algebraMap (𝓞 K) (𝓞 H)) = Ideal.span {algebraMap (𝓞 K) (𝓞 H) α}
      rw [hspan, Ideal.map_span, Set.image_singleton]

omit [NumberField.IsTotallyReal F] [IsAbelianGalois F H] in
lemma rayClassExtTower_idealClass (K : Type) [Field K] [NumberField K]
    [Algebra F K] [Algebra K H] [IsScalarTower F K H]
    (T : Finset (HeightOneSpectrum (𝓞 F)))
    (J : integralIdealsPrimeTo (smoothingModulusT F K T)) :
    rayClassExtTower F H K T (idealClass (smoothingModulusT F K T) J) =
      idealClass (smoothingModulusT F H T) (mapIntegralIdealsExt F H K T J) :=
  idealClassLift_idealClass _ _ J

omit [NumberField.IsTotallyReal F] [IsAbelianGalois F H] in
lemma rayClassAutT_rayClassExtTower (K : Type) [Field K] [NumberField K]
    [Algebra F K] [Algebra K H] [IsScalarTower F K H]
    (T : Finset (HeightOneSpectrum (𝓞 F))) (σ : H ≃ₐ[F] H) (σK : K ≃ₐ[F] K)
    (hσ : ∀ y : K, algebraMap K H (σK y) = σ (algebraMap K H y))
    (x : RayClassGroup (smoothingModulusT F K T)) :
    rayClassAutT T σ (rayClassExtTower F H K T x) =
      rayClassExtTower F H K T (rayClassAutT T σK x) := by
  refine DFunLike.congr_fun (RayClassGroup.hom_ext (f := (rayClassAutT T σ).comp (rayClassExtTower F H K T))
    (g := (rayClassExtTower F H K T).comp (rayClassAutT T σK)) <| MonoidHom.ext fun J => ?_) x
  simp only [MonoidHom.comp_apply, rayClassExtTower_idealClass, rayClassAutT_idealClass]
  congr 1
  apply Subtype.ext
  change Ideal.map _ (Ideal.map _ J.1) = Ideal.map _ (Ideal.map _ J.1)
  rw [Ideal.map_map, Ideal.map_map]
  congr 1
  ext y
  exact (hσ (y : K)).symm

end NumberTheoryHelpers

end RayClassExt

end Lib.BrumerStark.ClassNumber
