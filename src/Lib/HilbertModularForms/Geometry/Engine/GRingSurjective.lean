module

public import TauCeti.RingTheory.RegularLocalRing.GRing
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Quotient & Finite-Type Closure of G-Rings (`G3` Step 1)

Proves `IsGRing` passes to quotients (`isGRing_quotient`), surjective images
(`isGRing_of_surjective`), and finite-type algebras over any ring whose polynomial rings are
G-rings (`isGRing_of_finiteType_of_mvPolynomial`). Also exposes the completion-of-quotient fiber
equivalence `fiber_adicCompletion_quotient_geometricallyRegular_iff` for lifting char-`p` formal
fibers from `(ZMod p)[x₁..xₙ]` to `ℤ[x₁..xₙ]`.
-/

@[expose] public section

noncomputable section

open IsLocalRing TauCeti.Excellence
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.Engine

universe u v

private theorem map_maximalIdeal_quotient {A : Type u} [CommRing A] [IsLocalRing A]
    (J : Ideal A) [Nontrivial (A ⧸ J)] :
    have : IsLocalRing (A ⧸ J) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
    (maximalIdeal A).map (Ideal.Quotient.mk J) = maximalIdeal (A ⧸ J) := by
  have : IsLocalRing (A ⧸ J) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  exact IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk J)
    Ideal.Quotient.mk_surjective

private def adicCompletionQuotientEquiv {A : Type u} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] (J : Ideal A) (hJ : J ≤ maximalIdeal A) :
    have : Nontrivial (A ⧸ J) :=
      Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top hJ)
    have : IsLocalRing (A ⧸ J) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
    (AdicCompletion (maximalIdeal A) A ⧸
      J.map (algebraMap A (AdicCompletion (maximalIdeal A) A))) ≃ₐ[A]
      AdicCompletion (maximalIdeal (A ⧸ J)) (A ⧸ J) := by
  have : Nontrivial (A ⧸ J) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top hJ)
  have : IsLocalRing (A ⧸ J) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  let 𝔪 := maximalIdeal A
  let Abar := A ⧸ J
  let 𝔪bar := maximalIdeal Abar
  let Â := AdicCompletion 𝔪 A
  let Âbar := AdicCompletion 𝔪bar Abar
  have hmax : 𝔪.map (Ideal.Quotient.mk J) = 𝔪bar := map_maximalIdeal_quotient J
  have hle : 𝔪 ≤ 𝔪bar.comap (Algebra.ofId A Abar) := Ideal.map_le_iff_le_comap.mp hmax.le
  let φ : Â →ₐ[A] Âbar := AdicCompletion.mapₐ (Algebra.ofId A Abar) hle
  have hker : J.map (algebraMap A Â) ≤ RingHom.ker φ.toRingHom := by
    refine Ideal.map_le_iff_le_comap.mpr fun j hj ↦ ?_
    rw [Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AdicCompletion.algebraMap_apply, AdicCompletion.mapₐ_of]
    change AdicCompletion.of 𝔪bar Abar (Ideal.Quotient.mk J j) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hj, map_zero]
  let ψ : (Â ⧸ J.map (algebraMap A Â)) →ₐ[A] Âbar := Ideal.Quotient.liftₐ _ φ hker
  refine AlgEquiv.ofBijective ψ ?_
  have : Module.Finite A Abar :=
    Module.Finite.of_surjective (Algebra.linearMap A Abar) Ideal.Quotient.mk_surjective
  let e₁ : (Â ⧸ J.map (algebraMap A Â)) ≃ₐ[Â] Â ⊗[A] Abar :=
    Algebra.TensorProduct.quotIdealMapEquivTensorQuot Â J
  let e₂ : Â ⊗[A] Abar ≃ₗ[Â] AdicCompletion 𝔪 Abar :=
    AdicCompletion.ofTensorProductEquivOfFiniteNoetherian 𝔪 Abar
  have hsub (n : ℕ) : (𝔪 ^ n • (⊤ : Submodule A Abar)) =
      (𝔪bar ^ n • (⊤ : Submodule Abar Abar)).restrictScalars A := by
    ext x
    rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Submodule.restrictScalars_mem,
      Ideal.smul_top_eq_map, Algebra.algebraMap_self, Ideal.map_id, ← hmax, ← Ideal.map_pow]
    rfl
  let q (n : ℕ) : Abar ⧸ (𝔪 ^ n • (⊤ : Submodule A Abar)) ≃+
      Abar ⧸ (𝔪bar ^ n • (⊤ : Submodule Abar Abar)) :=
    (Submodule.quotEquivOfEq _ _ (hsub n)).toAddEquiv.trans
      (Submodule.Quotient.restrictScalarsEquiv A (𝔪bar ^ n • (⊤ : Submodule Abar Abar)))
  have hq_mk (n : ℕ) (a : Abar) :
      q n (Submodule.Quotient.mk a) = Submodule.Quotient.mk a := by
    simp only [q, AddEquiv.trans_apply, LinearEquiv.coe_toAddEquiv]
    rfl
  let e₃ : AdicCompletion 𝔪 Abar ≃ AdicCompletion 𝔪bar Abar :=
    { toFun := fun x ↦ ⟨fun n ↦ q n (x.val n), fun {m n} hmn ↦ by
        obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
        have hm : x.val m = Submodule.Quotient.mk a :=
          (x.property hmn).symm.trans (by rw [← ha]; rfl)
        dsimp only
        rw [← ha, hm, hq_mk, hq_mk]
        rfl⟩
      invFun := fun y ↦ ⟨fun n ↦ (q n).symm (y.val n), fun {m n} hmn ↦ by
        obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (y.val n)
        have hm : y.val m = Submodule.Quotient.mk a :=
          (y.property hmn).symm.trans (by rw [← ha]; rfl)
        dsimp only
        rw [← ha, hm, ← hq_mk m a, ← hq_mk n a, AddEquiv.symm_apply_apply,
          AddEquiv.symm_apply_apply]
        rfl⟩
      left_inv := fun x ↦ by
        ext n
        obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
        dsimp only
        rw [← ha, hq_mk, ← hq_mk n a, AddEquiv.symm_apply_apply]
      right_inv := fun y ↦ by
        ext n
        obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (y.val n)
        dsimp only
        rw [← ha, ← hq_mk n a, AddEquiv.apply_symm_apply] }
  have hcomp : (ψ : (Â ⧸ J.map (algebraMap A Â)) → Âbar) = e₃ ∘ e₂ ∘ e₁ := by
    ext1 x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    change φ x = e₃ (x • AdicCompletion.of 𝔪 Abar 1)
    ext n
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ 𝔪 n x)
    have hxn : x.val n = Submodule.Quotient.mk r := by
      rw [← AdicCompletion.eval_apply, ← AdicCompletion.factor_evalₐ_eq_eval 𝔪 x (by simp),
        ← hr, Ideal.Quotient.factor_mk]
      rfl
    have hlhs : (φ x).val n = Submodule.Quotient.mk (Ideal.Quotient.mk J r) := by
      have h1 : AdicCompletion.evalₐ 𝔪bar n (φ x) =
          Ideal.Quotient.mk (𝔪bar ^ n) (Ideal.Quotient.mk J r) := by
        rw [AdicCompletion.evalₐ_mapₐ, ← hr, Ideal.quotientMap_mk]
        rfl
      rw [← AdicCompletion.eval_apply, ← AdicCompletion.factor_evalₐ_eq_eval 𝔪bar (φ x) (by simp),
        h1, Ideal.Quotient.factor_mk]
      rfl
    have hrhs : (e₃ (x • AdicCompletion.of 𝔪 Abar 1)).val n =
        Submodule.Quotient.mk (Ideal.Quotient.mk J r) := by
      change q n (x.val n • Submodule.Quotient.mk (1 : Abar)) = _
      rw [hxn]
      change q n (Submodule.Quotient.mk (r • (1 : Abar))) = _
      rw [hq_mk]
      exact congrArg Submodule.Quotient.mk (by simp [Algebra.smul_def]; rfl)
    exact hlhs.trans hrhs.symm
  rw [hcomp]
  exact e₃.bijective.comp (e₂.bijective.comp e₁.bijective)

/-- For a Noetherian local ring `A`, an ideal `J ≤ maximalIdeal A`, and a prime `P` of `A` with
`J ≤ P`, the formal fiber of `A ⧸ J` at `P.map (Ideal.Quotient.mk J)` is geometrically regular if
and only if the formal fiber of `A` at `P` is geometrically regular. -/
theorem geometricallyRegular_fiber_adicCompletion_quotient_iff
    {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (J : Ideal A) (hJ : J ≤ maximalIdeal A)
    (P : Ideal A) [P.IsPrime] (hJP : J ≤ P) :
    haveI : Nontrivial (A ⧸ J) :=
      Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top hJ)
    haveI : IsLocalRing (A ⧸ J) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
    let Pbar : Ideal (A ⧸ J) := P.map (Ideal.Quotient.mk J)
    haveI : Pbar.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rwa [Ideal.mk_ker])
    GeometricallyRegular Pbar.ResidueField
      (Pbar.Fiber (AdicCompletion (maximalIdeal (A ⧸ J)) (A ⧸ J))) ↔
    GeometricallyRegular P.ResidueField
      (P.Fiber (AdicCompletion (maximalIdeal A) A)) := by
  have : Nontrivial (A ⧸ J) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top hJ)
  have : IsLocalRing (A ⧸ J) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  let Pbar : Ideal (A ⧸ J) := P.map (Ideal.Quotient.mk J)
  have : Pbar.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rwa [Ideal.mk_ker])
  let Â := AdicCompletion (maximalIdeal A) A
  let Âbar := AdicCompletion (maximalIdeal (A ⧸ J)) (A ⧸ J)
  have : IsScalarTower A (A ⧸ J) Âbar := .of_algebraMap_eq' rfl
  let eC : (A ⧸ J) ⊗[A] Â ≃ₐ[A ⧸ J] Âbar :=
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor Â J).symm.trans
      (AlgEquiv.extendScalarsOfSurjective Ideal.Quotient.mk_surjective
        (adicCompletionQuotientEquiv J hJ))
  let eF₁ : Pbar.ResidueField ⊗[A] Â ≃ₐ[Pbar.ResidueField] Pbar.Fiber Âbar :=
    (Algebra.TensorProduct.cancelBaseChange A (A ⧸ J) Pbar.ResidueField Pbar.ResidueField Â).symm.trans
      (Algebra.TensorProduct.congr AlgEquiv.refl eC)
  have hP : P = Pbar.comap (Ideal.Quotient.mk J) := by
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
      sup_eq_left.mpr hJP]
  let : Algebra P.ResidueField Pbar.ResidueField :=
    (Ideal.ResidueField.map P Pbar (Ideal.Quotient.mk J) hP).toAlgebra
  have : IsScalarTower A P.ResidueField Pbar.ResidueField := .of_algebraMap_eq fun r ↦
    (IsScalarTower.algebraMap_apply A (A ⧸ J) Pbar.ResidueField r).trans
      (Ideal.ResidueField.map_algebraMap P Pbar (Ideal.Quotient.mk J) hP r).symm
  have hκ : Function.Bijective (algebraMap P.ResidueField Pbar.ResidueField) :=
    (RingHom.surjectiveOnStalks_of_surjective Ideal.Quotient.mk_surjective).residueFieldMap_bijective
      P Pbar hP
  let eF₂ : Pbar.ResidueField ⊗[P.ResidueField] (P.Fiber Â) ≃ₐ[Pbar.ResidueField] Pbar.Fiber Âbar :=
    (Algebra.TensorProduct.cancelBaseChange A P.ResidueField Pbar.ResidueField Pbar.ResidueField Â).trans
      eF₁
  exact ⟨fun _ ↦ (geometricallyRegular_tensorProduct_iff_of_bijective hκ (P.Fiber Â)).mp
      eF₂.symm.geometricallyRegular,
    fun _ ↦ have := (geometricallyRegular_tensorProduct_iff_of_bijective hκ (P.Fiber Â)).mpr ‹_›
      eF₂.geometricallyRegular⟩

/-- Every quotient of a G-ring is a G-ring. -/
theorem isGRing_quotient {R : Type u} [CommRing R] [IsGRing R] (I : Ideal R) :
    IsGRing (R ⧸ I) := by
  refine ⟨inferInstance, fun qbar _ ↦ ?_⟩
  let q := qbar.comap (Ideal.Quotient.mk I)
  have hIq : I ≤ q := by
    rw [← Ideal.mk_ker (I := I)]
    exact Ideal.comap_mono bot_le
  let A := Localization.AtPrime q
  let J := I.map (algebraMap R A)
  have hJ : J ≤ maximalIdeal A := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.map_mono hIq
  have : Nontrivial (A ⧸ J) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top hJ)
  have : IsLocalRing (A ⧸ J) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  have hsub : Submonoid.map (Ideal.Quotient.mk I) q.primeCompl = qbar.primeCompl := by
    ext y
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨x, hy, rfl⟩
  let φ : A →+* Localization.AtPrime qbar :=
    IsLocalization.map (Localization.AtPrime qbar) (Ideal.Quotient.mk I)
      (hsub.symm ▸ q.primeCompl.le_comap_map)
  have hloc : IsLocalization (Submonoid.map (Ideal.Quotient.mk I) q.primeCompl)
      (Localization.AtPrime qbar) := by
    rw [hsub]
    infer_instance
  have hsurj : Function.Surjective φ :=
    IsLocalization.map_surjective_of_surjective (M := q.primeCompl) (S := A)
      (Q := Localization.AtPrime qbar) (g := Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have hker : RingHom.ker φ = J := by
    rw [IsLocalization.ker_map (Localization.AtPrime qbar) (Ideal.Quotient.mk I) hsub, Ideal.mk_ker]
  let e : (A ⧸ J) ≃+* Localization.AtPrime qbar :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  suffices h : RegularAlgebraMap (A ⧸ J) (AdicCompletion (maximalIdeal (A ⧸ J)) (A ⧸ J)) from
    e.regularAlgebraMap_adicCompletion (IsLocalRing.map_ringEquiv_maximalIdeal e)
  refine ⟨AdicCompletion.flat_of_isNoetherian _, fun Pbar _ ↦ ?_⟩
  let P := Pbar.comap (Ideal.Quotient.mk J)
  have hJP : J ≤ P := by
    rw [← Ideal.mk_ker (I := J)]
    exact Ideal.comap_mono bot_le
  have hPbar : P.map (Ideal.Quotient.mk J) = Pbar :=
    Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective Pbar
  have hfib : GeometricallyRegular P.ResidueField (P.Fiber (AdicCompletion (maximalIdeal A) A)) :=
    inferInstance
  have hiff := (geometricallyRegular_fiber_adicCompletion_quotient_iff J hJ P hJP).mpr hfib
  have eP : (⟨P.map (Ideal.Quotient.mk J), Ideal.map_isPrime_of_surjective
      Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])⟩ : PrimeSpectrum (A ⧸ J)) =
      ⟨Pbar, ‹_›⟩ :=
    PrimeSpectrum.ext hPbar
  exact (congrArg (fun x : PrimeSpectrum (A ⧸ J) ↦ GeometricallyRegular x.asIdeal.ResidueField
    (x.asIdeal.Fiber (AdicCompletion (maximalIdeal (A ⧸ J)) (A ⧸ J)))) eP).mp hiff

/-- Every surjective homomorphic image of a G-ring is a G-ring. -/
theorem isGRing_of_surjective {R : Type u} {S : Type v} [CommRing R] [CommRing S] [IsGRing R]
    (f : R →+* S) (hf : Function.Surjective f) : IsGRing S :=
  have : IsGRing (R ⧸ RingHom.ker f) := isGRing_quotient (RingHom.ker f)
  IsGRing.of_ringEquiv (RingHom.quotientKerEquivOfSurjective hf)

/-- If `MvPolynomial (Fin n) R` is a G-ring for all `n : ℕ`, then every finite-type `R`-algebra
is a G-ring. -/
theorem isGRing_of_finiteType_of_mvPolynomial {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.FiniteType R S]
    (hpoly : ∀ n : ℕ, IsGRing (MvPolynomial (Fin n) R)) : IsGRing S := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ‹Algebra.FiniteType R S›
  have := hpoly n
  exact isGRing_of_surjective f.toRingHom hf

end Lib.HilbertModularForms.Geometry.Engine
