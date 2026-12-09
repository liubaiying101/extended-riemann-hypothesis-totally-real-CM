module

public import Lib.BrumerStark.Statement.OddTarget
import Mathlib.Tactic.Lemma
import TauCeti.LinearAlgebra.FreeModule.PID
import TauCeti.RingTheory.Idempotents.Corner.Basic

/-!
# Ring-Theoretic Properties of `ℤ_ℓ[G]⁻`

Establishes the basic ring-theoretic properties of `R = ellMinusGroupRing F H ℓ = ℤ_ℓ[G] / (1 + c)`
for an odd prime `ℓ`: invertibility of `2`, `c = -1`, flatness over `ℤ[G]`, freeness and finiteness
over `ℤ_ℓ`, and finiteness of `MaximalSpectrum R`.
-/

@[expose] public section

noncomputable section

open NumberField
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative

namespace Lib.BrumerStark.RitterWeiss

variable (ℓ : ℕ) [Fact ℓ.Prime]
  (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]

private lemma isUnit_two_padicInt : ℓ ≠ 2 → IsUnit (2 : ℤ_[ℓ]) := by
  intro hℓ_odd
  rw [IsLocalRing.notMem_maximalIdeal.symm, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_ofNat]
  intro h0
  change ((2 : ℕ) : ZMod ℓ) = 0 at h0
  rw [ZMod.natCast_eq_zero_iff] at h0
  rcases (Nat.dvd_prime Nat.prime_two).mp h0 with h1 | h2
  · exact (Fact.out : ℓ.Prime).ne_one h1
  · exact hℓ_odd h2

/-- For an odd prime `ℓ`, `2` is a unit in `R = ℤ_ℓ[G]⁻`. -/
theorem isUnit_two_ellMinusGroupRing (hℓ_odd : ℓ ≠ 2) :
    IsUnit (2 : ellMinusGroupRing F H ℓ) := by
  simpa only [map_ofNat] using
    (isUnit_two_padicInt ℓ hℓ_odd).map (algebraMap ℤ_[ℓ] (ellMinusGroupRing F H ℓ))

/-- Complex conjugation acts as `-1` in `R = ℤ_ℓ[G]⁻`. -/
theorem algebraMap_cmConjAut_ellMinusGroupRing :
    algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (ellMinusGroupRing F H ℓ)
      (MonoidAlgebra.single (cmConjAut F H) (1 : ℤ)) = -1 := by
  apply eq_neg_of_add_eq_zero_left
  have hmem : MonoidAlgebra.single (1 : H ≃ₐ[F] H) (1 : ℤ_[ℓ]) +
      MonoidAlgebra.single (cmConjAut F H) (1 : ℤ_[ℓ]) ∈
      Ideal.span {MonoidAlgebra.single (1 : H ≃ₐ[F] H) (1 : ℤ_[ℓ]) +
        MonoidAlgebra.single (cmConjAut F H) (1 : ℤ_[ℓ])} :=
    Ideal.subset_span rfl
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_add] at hmem
  rw [IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ (H ≃ₐ[F] H))
    (MonoidAlgebra ℤ_[ℓ] (H ≃ₐ[F] H)) (ellMinusGroupRing F H ℓ)]
  dsimp only [ellMinusGroupRing, minusGroupRing]
  rw [Ideal.Quotient.algebraMap_eq, MonoidAlgebra.algebraMap_def, MonoidAlgebra.mapRingHom_single,
    eq_intCast, Int.cast_one]
  simpa only [← MonoidAlgebra.one_def, map_one, add_comm] using hmem

private lemma exists_minusIdempotent_equiv (hℓ_odd : ℓ ≠ 2) :
    ∃ (e : MonoidAlgebra ℤ_[ℓ] (H ≃ₐ[F] H)) (he : IsIdempotentElem e),
      Nonempty (ellMinusGroupRing F H ℓ ≃ₗ[MonoidAlgebra ℤ (H ≃ₐ[F] H)] he.Corner) ∧
      Nonempty (ellMinusGroupRing F H ℓ ≃ₗ[ℤ_[ℓ]] he.Corner) := by
  let G := H ≃ₐ[F] H
  let c := cmConjAut F H
  let u₂ : ℤ_[ℓ]ˣ := (isUnit_two_padicInt ℓ hℓ_odd).unit
  let u₂inv : ℤ_[ℓ] := (u₂⁻¹ : ℤ_[ℓ]ˣ)
  have hu₂ : (u₂ : ℤ_[ℓ]) = 2 := (isUnit_two_padicInt ℓ hℓ_odd).unit_spec
  have h2u : u₂inv * 2 = 1 := by rw [← hu₂]; exact Units.inv_mul u₂
  let oneMinusC : MonoidAlgebra ℤ_[ℓ] G := MonoidAlgebra.single 1 1 - MonoidAlgebra.single c 1
  let onePlusC : MonoidAlgebra ℤ_[ℓ] G := MonoidAlgebra.single 1 1 + MonoidAlgebra.single c 1
  let e : MonoidAlgebra ℤ_[ℓ] G := u₂inv • oneMinusC
  have honeMinusC_sq : oneMinusC * oneMinusC = (2 : ℤ_[ℓ]) • oneMinusC := by
    have hc2 : c * c = 1 := cmConjAut_mul_self F H
    simp only [oneMinusC, sub_mul, mul_sub, MonoidAlgebra.single_mul_single, one_mul, mul_one, hc2]
    rw [two_smul]
    abel
  have he : IsIdempotentElem e := by
    change e * e = e
    calc e * e = (u₂inv * u₂inv) • (oneMinusC * oneMinusC) := by
          simp only [e, smul_mul_smul_comm]
      _ = (u₂inv * (u₂inv * 2)) • oneMinusC := by
          rw [honeMinusC_sq, smul_smul, mul_assoc]
      _ = e := by rw [h2u, mul_one]
  have h1e : 1 - e = u₂inv • onePlusC := by
    have h1 : (1 : MonoidAlgebra ℤ_[ℓ] G) = u₂inv • ((2 : ℤ_[ℓ]) • MonoidAlgebra.single 1 1) := by
      rw [smul_smul, h2u, one_smul, MonoidAlgebra.one_def]
    calc 1 - e = u₂inv • ((2 : ℤ_[ℓ]) • MonoidAlgebra.single 1 1 - oneMinusC) := by
          rw [h1, smul_sub]
      _ = u₂inv • onePlusC := by
          congr 1; simp only [oneMinusC, onePlusC, two_smul]; abel
  have hspan : Ideal.span {1 - e} = Ideal.span {onePlusC} := by
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · intro x hx; rw [Set.mem_singleton_iff.mp hx, h1e, Algebra.smul_def]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    · intro x hx; rw [Set.mem_singleton_iff.mp hx]
      have h2e : onePlusC = (2 : ℤ_[ℓ]) • (1 - e) := by
        rw [h1e, smul_smul, ← hu₂, show (u₂ : ℤ_[ℓ]) * u₂inv = 1 from Units.mul_inv u₂, one_smul]
      rw [h2e, Algebra.smul_def]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  have hc : IsMulCentral e :=
    ⟨fun _ ↦ Commute.all _ _, fun _ _ ↦ (mul_assoc _ _ _).symm, fun _ _ ↦ mul_assoc _ _ _⟩
  let φG := he.compressAlgHom (MonoidAlgebra ℤ G) hc
  let φZ := he.compressAlgHom ℤ_[ℓ] hc
  have hkerG : RingHom.ker φG = Ideal.span {onePlusC} :=
    (he.ker_compressAlgHom (MonoidAlgebra ℤ G) hc).trans hspan
  have hkerZ : RingHom.ker φZ = Ideal.span {onePlusC} :=
    (he.ker_compressAlgHom ℤ_[ℓ] hc).trans hspan
  let eG : ellMinusGroupRing F H ℓ ≃ₐ[MonoidAlgebra ℤ G] he.Corner :=
    (Ideal.quotientEquivAlgOfEq (MonoidAlgebra ℤ G) hkerG.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective (he.compressAlgHom_surjective (MonoidAlgebra ℤ G) hc))
  let eZ : ellMinusGroupRing F H ℓ ≃ₐ[ℤ_[ℓ]] he.Corner :=
    (Ideal.quotientEquivAlgOfEq ℤ_[ℓ] hkerZ.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective (he.compressAlgHom_surjective ℤ_[ℓ] hc))
  exact ⟨e, he, ⟨eG.toLinearEquiv⟩, ⟨eZ.toLinearEquiv⟩⟩

omit [NumberField F] [NumberField.IsTotallyReal F] [NumberField H] [NumberField.IsCMField H] in
private lemma flat_padicInt_groupRing :
    Module.Flat (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (MonoidAlgebra ℤ_[ℓ] (H ≃ₐ[F] H)) := by
  let G := H ≃ₐ[F] H
  have : Module.Flat ℤ ℤ_[ℓ] := inferInstance
  have : Module.Flat (MonoidAlgebra ℤ G) (MonoidAlgebra ℤ G ⊗[ℤ] ℤ_[ℓ]) := inferInstance
  let φ₀ : MonoidAlgebra ℤ G ⊗[ℤ] ℤ_[ℓ] ≃ₗ[ℤ] MonoidAlgebra ℤ_[ℓ] G :=
    (Algebra.TensorProduct.comm ℤ (MonoidAlgebra ℤ G) ℤ_[ℓ]).toLinearEquiv.trans
      ((MonoidAlgebra.scalarTensorEquiv ℤ ℤ_[ℓ] (M := G)).toLinearEquiv.restrictScalars ℤ)
  have hφ₀ (p : MonoidAlgebra ℤ G) (a : ℤ_[ℓ]) :
      φ₀ (p ⊗ₜ[ℤ] a) = a • MonoidAlgebra.mapAlgHom G (Algebra.ofId ℤ ℤ_[ℓ]) p :=
    MonoidAlgebra.scalarTensorEquiv_tmul a p
  let φ : MonoidAlgebra ℤ G ⊗[ℤ] ℤ_[ℓ] ≃ₗ[MonoidAlgebra ℤ G] MonoidAlgebra ℤ_[ℓ] G :=
    { φ₀ with
      map_smul' := fun q x ↦ by
        change φ₀ (q • x) = q • φ₀ x
        induction x using TensorProduct.inductionOn with
        | tmul p a =>
          rw [TensorProduct.smul_tmul', smul_eq_mul, Algebra.smul_def, hφ₀, hφ₀, map_mul,
            Algebra.mul_smul_comm]
          rfl
        | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add] }
  exact Module.Flat.of_linearEquiv φ.symm

/-- For an odd prime `ℓ`, `R = ℤ_ℓ[G]⁻` is flat over `ℤ[G]` (a direct summand of `ℤ_ℓ[G]`). -/
theorem flat_ellMinusGroupRing (hℓ_odd : ℓ ≠ 2) :
    Module.Flat (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (ellMinusGroupRing F H ℓ) := by
  obtain ⟨e, he, ⟨eG⟩, -⟩ := exists_minusIdempotent_equiv ℓ F H hℓ_odd
  have : Module.Flat (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (MonoidAlgebra ℤ_[ℓ] (H ≃ₐ[F] H)) :=
    flat_padicInt_groupRing ℓ F H
  have hc : IsMulCentral e :=
    ⟨fun _ ↦ Commute.all _ _, fun _ _ ↦ (mul_assoc _ _ _).symm, fun _ _ ↦ mul_assoc _ _ _⟩
  let i : he.Corner →ₗ[MonoidAlgebra ℤ (H ≃ₐ[F] H)] MonoidAlgebra ℤ_[ℓ] (H ≃ₐ[F] H) :=
    { toFun := Subtype.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let r : MonoidAlgebra ℤ_[ℓ] (H ≃ₐ[F] H) →ₗ[MonoidAlgebra ℤ (H ≃ₐ[F] H)] he.Corner :=
    (he.compressAlgHom (MonoidAlgebra ℤ (H ≃ₐ[F] H)) hc).toLinearMap
  have hri : r.comp i = LinearMap.id := by
    ext b
    exact he.compressAlgHom_val (MonoidAlgebra ℤ (H ≃ₐ[F] H)) hc b
  have : Module.Flat (MonoidAlgebra ℤ (H ≃ₐ[F] H)) he.Corner :=
    Module.Flat.of_retract i r hri
  exact Module.Flat.of_linearEquiv eG

/-- For an odd prime `ℓ`, `R = ℤ_ℓ[G]⁻` is free as a `ℤ_ℓ`-module. -/
theorem free_padicInt_ellMinusGroupRing (hℓ_odd : ℓ ≠ 2) :
    Module.Free ℤ_[ℓ] (ellMinusGroupRing F H ℓ) := by
  obtain ⟨e, he, -, ⟨eZ⟩⟩ := exists_minusIdempotent_equiv ℓ F H hℓ_odd
  have : Module.Free ℤ_[ℓ] (MonoidAlgebra ℤ_[ℓ] (H ≃ₐ[F] H)) :=
    Module.Free.of_basis (MonoidAlgebra.basis (H ≃ₐ[F] H) ℤ_[ℓ])
  have : Module.Free ℤ_[ℓ] (TauCeti.cornerSubmodule ℤ_[ℓ] e e) :=
    Submodule.free_of_isPrincipalIdealRing _
  exact Module.Free.of_equiv (eZ.trans (he.cornerLinearEquivCornerSubmodule (R := ℤ_[ℓ]))).symm

/-- `R = ℤ_ℓ[G]⁻` is a finite `ℤ_ℓ`-module. -/
theorem finite_padicInt_ellMinusGroupRing :
    Module.Finite ℤ_[ℓ] (ellMinusGroupRing F H ℓ) := by
  have : Module.Finite ℤ_[ℓ] (MonoidAlgebra ℤ_[ℓ] (H ≃ₐ[F] H)) :=
    Module.Finite.of_basis (MonoidAlgebra.basis (H ≃ₐ[F] H) ℤ_[ℓ])
  exact Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ ℤ_[ℓ] _).toLinearMap Ideal.Quotient.mk_surjective

/-- `R = ℤ_ℓ[G]⁻` has finitely many maximal ideals. -/
theorem finite_maximalSpectrum_ellMinusGroupRing :
    Finite (MaximalSpectrum (ellMinusGroupRing F H ℓ)) := by
  let R := ellMinusGroupRing F H ℓ
  have : Module.Finite ℤ_[ℓ] R := finite_padicInt_ellMinusGroupRing ℓ F H
  let 𝔪 := IsLocalRing.maximalIdeal ℤ_[ℓ]
  let I : Ideal R := 𝔪.map (algebraMap ℤ_[ℓ] R)
  have hI_le : ∀ M : MaximalSpectrum R, I ≤ M.asIdeal := by
    intro M
    have hcomap_max : (M.asIdeal.comap (algebraMap ℤ_[ℓ] R)).IsMaximal :=
      Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap ℤ_[ℓ] R)
        (IsIntegral.of_finite ℤ_[ℓ]) M.asIdeal
    rw [Ideal.map_le_iff_le_comap, IsLocalRing.eq_maximalIdeal hcomap_max]
  let : Algebra (ℤ_[ℓ] ⧸ 𝔪) (R ⧸ I) :=
    Ideal.Quotient.algebraQuotientOfLEComap (Ideal.le_comap_map : 𝔪 ≤ I.comap (algebraMap ℤ_[ℓ] R))
  have : IsScalarTower ℤ_[ℓ] (ℤ_[ℓ] ⧸ 𝔪) (R ⧸ I) :=
    IsScalarTower.of_algebraMap_smul fun r x ↦ Quotient.inductionOn x fun _ ↦ rfl
  have : Module.Finite ℤ_[ℓ] (R ⧸ I) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ ℤ_[ℓ] I).toLinearMap Ideal.Quotient.mk_surjective
  have : Module.Finite (ℤ_[ℓ] ⧸ 𝔪) (R ⧸ I) :=
    Module.Finite.of_restrictScalars_finite ℤ_[ℓ] (ℤ_[ℓ] ⧸ 𝔪) (R ⧸ I)
  have : Finite (ℤ_[ℓ] ⧸ 𝔪) :=
    Finite.of_equiv (ZMod ℓ) PadicInt.residueField.symm.toEquiv
  have : Finite (R ⧸ I) := Module.finite_of_finite (ℤ_[ℓ] ⧸ 𝔪)
  have : Finite (Ideal (R ⧸ I)) := Finite.of_injective SetLike.coe SetLike.coe_injective
  refine Finite.of_injective (fun M : MaximalSpectrum R ↦ M.asIdeal.map (Ideal.Quotient.mk I)) ?_
  intro M₁ M₂ hM
  apply MaximalSpectrum.ext
  have hrestore (M : MaximalSpectrum R) :
      (M.asIdeal.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = M.asIdeal := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
    change M.asIdeal ⊔ RingHom.ker (Ideal.Quotient.mk I) = M.asIdeal
    rw [Ideal.mk_ker]
    exact sup_eq_left.mpr (hI_le M)
  rw [← hrestore M₁, ← hrestore M₂]
  exact congrArg (Ideal.comap (Ideal.Quotient.mk I)) hM

end Lib.BrumerStark.RitterWeiss
