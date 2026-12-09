module

public import Lib.BrumerStark.Interface.DyadicCongruenceDatum
import Lib.BrumerStark.DyadicRibet.Cor72AlgebraHelper2
import Lib.BrumerStark.DyadicRibet.Cor72AlgebraHelper3

/-!
# BS2 Corollary 7.2: High-Ring Involution, Fitting Quotient Transfer, and Faithful-Flat Descent

Provides the algebraic half of `DyadicRibetTrackProp` (`BS2` Cor. 7.2, `L530–533`, and `L369`):
* `dyadicHiRingInvolution`: the `#`-involution `σ ↦ σ⁻¹` on `R_hi(O) = O[G]⁻ / Ann(τ - 1)`;
* `dyadicHiRingBaseChangeHom`: the base-change map `R_hi →+* O₀ ⊗_{ℤ_2} R_hi = R_hi(O₀)`;
* `dyadicHiRing_exists_retraction`: `R_hi`-linear retraction `R_hi(O₀) →ₗ[R_hi] R_hi` for finite
  `ℤ_2`-DVR `O₀`;
* `cor72_unit_case`: the trivial unit disjunct `DyadicThetaIsUnit D Θ_sharp`;
* `cor72_descent_from_O₀`: faithful-flat descent of `2^g θ = Θ` and `Fitt_{R_hi}(∇) ⊆ (θ)` from
  `R_hi(O₀)` down to `R_hi` (`BS2` L369);
* `cor72_fitting_of_surj_quotient`: transfer of `Fitt_𝕋(N) ⊆ ker φ` along a surjection
  `R ⊗_{ℤ[G]} ∇ ↠ (N / I N)^#`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative

namespace Lib.BrumerStark.DyadicRibet

section HighRingInvolution

variable (F H O : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H] [CommRing O]

/-- `minusGroupRingInvolution` preserves `Ann(τ - 1)` since `τ⁻¹ - 1 = -τ⁻¹ (τ - 1)`. -/
theorem annihilatorIdeal_tau_map_involution (τ : H ≃ₐ[F] H) :
    Ideal.map
      (minusGroupRingInvolution O (H ≃ₐ[F] H) (cmConjAut F H) (cmConjAut_mul_self F H)).toRingHom
      (annihilatorIdeal (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H))
        (minusGroupRing O (H ≃ₐ[F] H) (cmConjAut F H)) (MonoidAlgebra.single τ (1 : ℤ) - 1))) =
    annihilatorIdeal (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H))
      (minusGroupRing O (H ≃ₐ[F] H) (cmConjAut F H)) (MonoidAlgebra.single τ (1 : ℤ) - 1)) :=
  Cor72AlgebraHelper.annihilatorIdeal_tau_map_involution F H O τ

/-- The `#`-involution `σ ↦ σ⁻¹` on `dyadicHiRingOver F H O τ` (`BS2` L532). -/
def dyadicHiRingInvolution (τ : H ≃ₐ[F] H) :
    dyadicHiRingOver F H O τ ≃+* dyadicHiRingOver F H O τ :=
  Ideal.quotientEquiv _ _
    (minusGroupRingInvolution O (H ≃ₐ[F] H) (cmConjAut F H) (cmConjAut_mul_self F H))
    (annihilatorIdeal_tau_map_involution F H O τ).symm

/-- Compatibility of `dyadicHiRingInvolution` with `groupRingInvolution` on `ℤ[G]`. -/
theorem dyadicHiRingInvolution_algebraMap (τ : H ≃ₐ[F] H) (z : MonoidAlgebra ℤ (H ≃ₐ[F] H)) :
    dyadicHiRingInvolution F H O τ (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) _ z) =
      algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) _ (groupRingInvolution ℤ (H ≃ₐ[F] H) z) :=
  Cor72AlgebraHelper.dyadicHiRingInvolution_algebraMap F H O τ z

theorem dyadicHiRingInvolution_symm_eq_self (τ : H ≃ₐ[F] H) (r : dyadicHiRingOver F H O τ) :
    dyadicHiRingInvolution F H O τ (dyadicHiRingInvolution F H O τ r) = r :=
  Cor72AlgebraHelper.dyadicHiRingInvolution_symm_eq_self F H O τ r

end HighRingInvolution

section BaseChangeAndDescent

variable {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]

/-- Forward ring homomorphism `ℤ_2[G] →+* O[G]` induced by `algebraMap ℤ_[2] O`. -/
def monoidAlgebraBaseChangeHom (O : Type) [CommRing O] [Algebra ℤ_[2] O] :
    MonoidAlgebra ℤ_[2] (H ≃ₐ[F] H) →+* MonoidAlgebra O (H ≃ₐ[F] H) :=
  let f₀ : ℤ_[2] →+* MonoidAlgebra O (H ≃ₐ[F] H) :=
    (algebraMap O (MonoidAlgebra O (H ≃ₐ[F] H))).comp (algebraMap ℤ_[2] O)
  { toAddMonoidHom := MonoidAlgebra.liftNC f₀.toAddMonoidHom (MonoidAlgebra.of O (H ≃ₐ[F] H))
    map_one' := MonoidAlgebra.liftNC_one f₀ (MonoidAlgebra.of O (H ≃ₐ[F] H))
    map_mul' := fun a b ↦
      MonoidAlgebra.liftNC_mul f₀ (MonoidAlgebra.of O (H ≃ₐ[F] H)) a b
        (fun _ ↦ Commute.all _ _) }

/-- Forward map `ℤ_2[G]⁻ →+* O[G]⁻` induced by `algebraMap ℤ_[2] O`. -/
def minusGroupRingBaseChangeHom (O : Type) [CommRing O] [Algebra ℤ_[2] O] :
    minusGroupRing ℤ_[2] (H ≃ₐ[F] H) (cmConjAut F H) →+*
      minusGroupRing O (H ≃ₐ[F] H) (cmConjAut F H) :=
  Ideal.Quotient.lift _
    ((Ideal.Quotient.mk _).comp (monoidAlgebraBaseChangeHom (F := F) (H := H) O))
    (fun x hx ↦ by
      rw [Ideal.mem_span_singleton] at hx
      rcases hx with ⟨q, rfl⟩
      rw [RingHom.comp_apply, map_mul, map_add]
      have h1 : ∀ g : H ≃ₐ[F] H,
          monoidAlgebraBaseChangeHom (F := F) (H := H) O (MonoidAlgebra.single g (1 : ℤ_[2])) =
            MonoidAlgebra.single g (1 : O) := fun g ↦ by
        simp [monoidAlgebraBaseChangeHom, MonoidAlgebra.liftNC_single]
      rw [h1, h1]
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr
        (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)))

theorem annihilatorIdeal_le_comap_baseChange (O : Type) [CommRing O] [Algebra ℤ_[2] O]
    (τ : H ≃ₐ[F] H) :
    ∀ x ∈ annihilatorIdeal (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H))
      (minusGroupRing ℤ_[2] (H ≃ₐ[F] H) (cmConjAut F H)) (MonoidAlgebra.single τ (1 : ℤ) - 1)),
      Ideal.Quotient.mk
        (annihilatorIdeal (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H))
          (minusGroupRing O (H ≃ₐ[F] H) (cmConjAut F H)) (MonoidAlgebra.single τ (1 : ℤ) - 1)))
        (minusGroupRingBaseChangeHom (F := F) (H := H) O x) = 0 :=
  Cor72AlgebraHelper.annihilatorIdeal_le_comap_baseChange O τ

/-- Base-change ring homomorphism `R_hi →+* R_hi(O)` (`BS2` L378). -/
def dyadicHiRingBaseChangeHom (O : Type) [CommRing O] [Algebra ℤ_[2] O] (τ : H ≃ₐ[F] H) :
    dyadicHiRing F H τ →+* dyadicHiRingOver F H O τ :=
  Ideal.Quotient.lift _
    ((Ideal.Quotient.mk _).comp (minusGroupRingBaseChangeHom (F := F) (H := H) O))
    (annihilatorIdeal_le_comap_baseChange O τ)

/-- Every finite `ℤ_[2]`-algebra that is a DVR has characteristic zero (`ℤ_[2] ↪ O₀`). -/
theorem charZero_of_finite_dvr_padic (O₀ : Type) [CommRing O₀] [IsDomain O₀]
    [IsDiscreteValuationRing O₀] [Algebra ℤ_[2] O₀] [Module.Finite ℤ_[2] O₀] :
    CharZero O₀ :=
  Cor72AlgebraHelper.charZero_of_finite_dvr_padic O₀

/-- For finite `ℤ_2`-DVR `O₀` and `D : DyadicData F H`, `R_hi → R_hi(O₀)` admits an
`R_hi`-linear retraction (splitting of `ℤ_[2] ↪ O₀` tensored with `R_hi`, `BS2` L369). -/
theorem dyadicHiRing_exists_retraction (D : DyadicData F H) (O₀ : Type) [CommRing O₀]
    [IsDomain O₀] [IsDiscreteValuationRing O₀] [Algebra ℤ_[2] O₀] [Module.Finite ℤ_[2] O₀] :
    letI : Algebra (dyadicHiRing F H D.τ) (dyadicHiRingOver F H O₀ D.τ) :=
      (dyadicHiRingBaseChangeHom (F := F) (H := H) O₀ D.τ).toAlgebra
    ∃ ret : dyadicHiRingOver F H O₀ D.τ →ₗ[dyadicHiRing F H D.τ] dyadicHiRing F H D.τ,
      ∀ r : dyadicHiRing F H D.τ,
        ret (dyadicHiRingBaseChangeHom (F := F) (H := H) O₀ D.τ r) = r :=
  Cor72AlgebraHelper.dyadicHiRing_exists_retraction D O₀

/-- `2` is a non-zerodivisor in `dyadicHiRingOver F H O₀ D.τ` for finite `ℤ_2`-DVR `O₀`. -/
theorem dyadicHiRingOver_two_mem_nonZeroDivisors (D : DyadicData F H) (O₀ : Type) [CommRing O₀]
    [IsDomain O₀] [IsDiscreteValuationRing O₀] [Algebra ℤ_[2] O₀] [Module.Finite ℤ_[2] O₀] :
    (2 : dyadicHiRingOver F H O₀ D.τ) ∈ nonZeroDivisors (dyadicHiRingOver F H O₀ D.τ) :=
  Cor72AlgebraHelper.dyadicHiRingOver_two_mem_nonZeroDivisors D O₀

/-- Unit case of `DyadicFittingHiProp` (`BS2` L442): if `Θ^# / 2^g` is a unit in `R_hi`,
then `Θ / 2^g` is a unit in `R_hi` and `(Θ / 2^g) = ⊤`. -/
theorem cor72_unit_case (D : DyadicData F H) (Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H))
    (RW : RitterWeissDatum₂ F H D.S D.T) (hunit : DyadicThetaIsUnit D Θ_sharp) :
    ∃ θ : dyadicHiRing F H D.τ,
      (2 : dyadicHiRing F H D.τ) ^ Module.finrank ℚ F * θ =
        algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (dyadicHiRing F H D.τ)
          (groupRingInvolution ℤ (H ≃ₐ[F] H) Θ_sharp) ∧
      ∀ x : dyadicHiRing F H D.τ,
        MemFittingIdealZero (dyadicHiRing F H D.τ)
          (dyadicHiRing F H D.τ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] RW.Nabla) x →
        x ∈ Ideal.span {θ} :=
  Cor72AlgebraHelper.cor72_unit_case D Θ_sharp RW hunit

/-- Faithful-flat descent of `DyadicFittingHiProp` from `R_hi(O₀)` to `R_hi` (`BS2` L369, L532). -/
theorem cor72_descent_from_O₀ (D : DyadicData F H) (Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H))
    (RW : RitterWeissDatum₂ F H D.S D.T) (E : DyadicCongruenceDatum F H D Θ_sharp)
    (hO₀ : ∀ y : dyadicHiRingOver F H E.O₀ D.τ,
      MemFittingIdealZero (dyadicHiRingOver F H E.O₀ D.τ)
        (dyadicHiRingOver F H E.O₀ D.τ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] RW.Nabla) y →
      dyadicHiRingInvolution F H E.O₀ D.τ y ∈ Ideal.span {E.x}) :
    ∃ θ : dyadicHiRing F H D.τ,
      (2 : dyadicHiRing F H D.τ) ^ Module.finrank ℚ F * θ =
        algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (dyadicHiRing F H D.τ)
          (groupRingInvolution ℤ (H ≃ₐ[F] H) Θ_sharp) ∧
      ∀ x : dyadicHiRing F H D.τ,
        MemFittingIdealZero (dyadicHiRing F H D.τ)
          (dyadicHiRing F H D.τ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] RW.Nabla) x →
        x ∈ Ideal.span {θ} :=
  Cor72AlgebraHelper.cor72_descent_from_O₀ D Θ_sharp RW E hO₀

end BaseChangeAndDescent

end Lib.BrumerStark.DyadicRibet
