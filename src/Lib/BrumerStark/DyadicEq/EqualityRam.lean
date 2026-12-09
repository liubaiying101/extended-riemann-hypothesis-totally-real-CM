module

public import Lib.BrumerStark.DyadicEq.InertiaNorm
import Lib.BrumerStark.Core.FittingBridge
import Lib.BrumerStark.DyadicEq.NablaOrder
import Mathlib.Tactic.TypeStar
import TauCeti.Algebra.Module.Presentation.Card
import TauCeti.RingTheory.FittingIdeal.BaseChange

/-!
# Inclusion Implies Equality on `R_hi` (BS2 Theorem 4.2, `L363–369`)

Combines:
* `RW.presentation` base-changed from `R₂ = ℤ_2[G]⁻` to `R_hi` (`quadraticPresentation_hi_tensor_nabla`),
* `DyadicFittingHiProp` (`Fitt_{R_hi}(R_hi ⊗ ∇) ⊆ (θ)`),
* `NablaOrder.nablaOrder_comp` (exact order equality on every DVR component `R_{Φ_j}`),
* `TauCeti.QuadraticPresentation.card_eq_of_isPrincipalIdealRing` and
  `Subring.natCard_quotient_span_singleton`,

to prove `TauCeti.fittingIdeal R_hi (R_hi ⊗_{ℤ[G]} RW.Nabla) 0 = Ideal.span {θ}`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti TauCeti.GlobalNumberFields
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct nonZeroDivisors IsMulCommutative

namespace Lib.BrumerStark.DyadicEq

section EqualityRam

variable {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]

/-- Base change of `RW.presentation` gives a quadratic presentation of `R_hi ⊗_{ℤ[G]} RW.Nabla`
over `R_hi`. -/
theorem quadraticallyPresented_hi_tensor_nabla (D : DyadicData F H)
    (RW : RitterWeissDatum₂ F H D.S D.T) :
    QuadraticallyPresented (dyadicHiRing F H D.τ)
      (dyadicHiRing F H D.τ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] RW.Nabla) := by
  have : IsScalarTower (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (twoMinusGroupRing F H)
      (dyadicHiRing F H D.τ) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact (RW.presentation.isQuadraticallyPresented.baseChange (dyadicHiRing F H D.τ)).of_equiv
    (TensorProduct.AlgebraTensorModule.cancelBaseChange (MonoidAlgebra ℤ (H ≃ₐ[F] H))
      (twoMinusGroupRing F H) (dyadicHiRing F H D.τ) (dyadicHiRing F H D.τ) RW.Nabla)

/-- Over an infinite PID, a finite quadratically presented module has nonzero relation
determinant. -/
theorem det_ne_zero_of_finite_quadraticPresentation {D N : Type*}
    [CommRing D] [IsDomain D] [IsPrincipalIdealRing D] [Infinite D]
    [AddCommGroup N] [Module D N] [Finite N]
    (P : QuadraticPresentation D N) : P.rel.det ≠ 0 := by
  have : Module.Finite D N := P.finite
  intro hdet
  have hfitt : TauCeti.fittingIdeal D N 0 = ⊥ := by
    simp [P.fittingIdeal_eq, hdet]
  have htor : Module.IsTorsion D N := by
    intro x
    obtain ⟨d₁, d₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun d : D ↦ d • x)
    refine ⟨⟨d₁ - d₂, mem_nonZeroDivisors_of_ne_zero (sub_ne_zero.mpr hne)⟩, ?_⟩
    change (d₁ - d₂) • x = 0
    rw [sub_smul, heq, sub_self]
  exact (TauCeti.fittingIdeal_zero_ne_bot_iff_isTorsion.mpr htor) hfitt

/-- Helper: if `Nat.card (R ⧸ Ideal.span {a}) = 1` in a commutative ring `R`, then `a` is a unit. -/
private theorem isUnit_of_natCard_quotient_span_eq_one {R : Type*} [CommRing R] {a : R}
    (hcard : Nat.card (R ⧸ Ideal.span {a}) = 1) : IsUnit a := by
  obtain ⟨_, huniq⟩ := Nat.card_eq_one_iff_unique.mp hcard
  have : Subsingleton (R ⧸ Ideal.span {a}) := inferInstance
  exact Ideal.span_singleton_eq_top.mp (Ideal.Quotient.subsingleton_iff.mp this)

/-- An element of `R_hi` whose image in every cyclotomic DVR component `R_{Φ_j}` (`j ∈ D.hiRange`)
is a unit is already a unit in `R_hi` (via `Subring.natCard_quotient_span_singleton` and
`dyadicHiRingPiMap_finiteIndex`). -/
theorem isUnit_of_forall_comp_isUnit (D : DyadicData F H) {u : dyadicHiRing F H D.τ}
    (hu : ∀ j (hj : j ∈ D.hiRange), IsUnit (D.dyadicHiRingToComp j hj u)) :
    IsUnit u := by
  let S : Subring (∀ j : D.hiRange, dyadicCompRing j.1) := D.dyadicHiRingPiMap.range.toSubring
  have : S.toAddSubgroup.FiniteIndex := D.dyadicHiRingPiMap_finiteIndex
  let e : dyadicHiRing F H D.τ ≃+* S :=
    RingEquiv.ofBijective D.dyadicHiRingPiMap.toRingHom.rangeRestrict
      ⟨fun a b hab ↦ D.dyadicHiRingPiMap_injective (congrArg Subtype.val hab),
        fun ⟨_, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩⟩
  let x : S := e u
  have hx_unit : IsUnit (x : ∀ j : D.hiRange, dyadicCompRing j.1) :=
    Pi.isUnit_iff.mpr fun j ↦ hu j.1 j.2
  have hx_nzd : (x : ∀ j : D.hiRange, dyadicCompRing j.1) ∈
      nonZeroDivisors (∀ j : D.hiRange, dyadicCompRing j.1) :=
    hx_unit.mem_nonZeroDivisors
  have : Subsingleton ((∀ j : D.hiRange, dyadicCompRing j.1) ⧸
      Ideal.span {(x : ∀ j : D.hiRange, dyadicCompRing j.1)}) :=
    Ideal.Quotient.subsingleton_iff.mpr (Ideal.span_singleton_eq_top.mpr hx_unit)
  have hcardP : Nat.card ((∀ j : D.hiRange, dyadicCompRing j.1) ⧸
      Ideal.span {(x : ∀ j : D.hiRange, dyadicCompRing j.1)}) = 1 :=
    Nat.card_unique
  have hcardS : Nat.card (S ⧸ Ideal.span {x}) = 1 := by
    rw [S.natCard_quotient_span_singleton hx_nzd, hcardP]
  have hmap : Ideal.span {x} = Ideal.map e.toRingHom (Ideal.span {u}) := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  let qe := Ideal.quotientEquiv (Ideal.span {u}) (Ideal.span {x}) e hmap
  exact isUnit_of_natCard_quotient_span_eq_one ((Nat.card_congr qe.toEquiv).trans hcardS)

/-- **BS2 Theorem 4.2** (`L363–369`): given the Fitting inclusion `Fitt_{R_hi}(R_hi ⊗ ∇) ⊆ (θ)`
with `2^g · θ = Θ_{S,T}` in `R_hi`, exact cardinality matching on every `R_{Φ_j}` forces the
Fitting equality `Fitt_{R_hi}(R_hi ⊗ ∇) = (θ)`. -/
theorem fittingIdeal_hi_eq_span_theta (D : DyadicData F H)
    (Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H))
    (hΘ : IsStickelbergerSharpT F H D.S D.T Θ_sharp)
    (RW : RitterWeissDatum₂ F H D.S D.T)
    (θ : dyadicHiRing F H D.τ)
    (hθ_eq : (2 : dyadicHiRing F H D.τ) ^ Module.finrank ℚ F * θ =
      algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (dyadicHiRing F H D.τ)
        (groupRingInvolution ℤ (H ≃ₐ[F] H) Θ_sharp))
    (hθ_le : ∀ x : dyadicHiRing F H D.τ,
      MemFittingIdealZero (dyadicHiRing F H D.τ)
        (dyadicHiRing F H D.τ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] RW.Nabla) x →
      x ∈ Ideal.span {θ}) :
    letI : Module.FinitePresentation (dyadicHiRing F H D.τ)
      (dyadicHiRing F H D.τ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] RW.Nabla) :=
      (quadraticallyPresented_hi_tensor_nabla D RW).finitePresentation
    TauCeti.fittingIdeal (dyadicHiRing F H D.τ)
        (dyadicHiRing F H D.τ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] RW.Nabla) 0 =
      Ideal.span {θ} := by
  obtain ⟨m, hm, A, ⟨e⟩⟩ :=
    isQuadraticallyPresented_iff_exists_linearEquiv.mp (quadraticallyPresented_hi_tensor_nabla D RW)
  let P := (QuadraticPresentation.cokernel hm A).map e
  have : Module.Finite (dyadicHiRing F H D.τ)
      (dyadicHiRing F H D.τ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] RW.Nabla) := P.finite
  have hdet_mem : P.rel.det ∈ Ideal.span {θ} :=
    hθ_le P.rel.det (memFittingIdealZero_of_mem_fittingIdeal
      (P.fittingIdeal_eq.symm ▸ Ideal.subset_span rfl))
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hdet_mem
  have hu_unit : IsUnit u := by
    refine isUnit_of_forall_comp_isUnit D fun j hj ↦ ?_
    have hj1 : 1 ≤ j := by
      have := (Finset.mem_Ioc.mp hj).1
      omega
    let : IsDomain (dyadicCompRing j) := isDomain_dyadicCompRing hj1
    let : IsDiscreteValuationRing (dyadicCompRing j) := isDiscreteValuationRing_dyadicCompRing hj1
    let : Infinite (dyadicCompRing j) := infinite_dyadicCompRing hj1
    let : Algebra (dyadicHiRing F H D.τ) (dyadicCompRing j) :=
      (D.dyadicHiRingToComp j hj).toRingHom.toAlgebra
    let Pj := P.baseChange (dyadicCompRing j)
    obtain ⟨hfin, -, hcard_nabla⟩ := nablaOrder_comp D Θ_sharp hΘ RW θ hθ_eq hj
    have hdetj_ne : Pj.rel.det ≠ 0 := det_ne_zero_of_finite_quadraticPresentation Pj
    have hdetj_eq : Pj.rel.det = D.dyadicHiRingToComp j hj u * D.dyadicHiRingToComp j hj θ := by
      have hdet_map : Pj.rel.det =
          (P.rel.map (algebraMap (dyadicHiRing F H D.τ) (dyadicCompRing j))).det :=
        congrArg Matrix.det (P.baseChange_rel (dyadicCompRing j))
      rw [hdet_map, ← (algebraMap (dyadicHiRing F H D.τ) (dyadicCompRing j)).mapMatrix_apply,
        ← RingHom.map_det]
      change D.dyadicHiRingToComp j hj P.rel.det = _
      rw [hu, map_mul, mul_comm]
    have huj_ne : D.dyadicHiRingToComp j hj u ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hdetj_eq
      exact hdetj_ne hdetj_eq
    have hcard_mul : Nat.card (dyadicCompRing j ⧸ Ideal.span {Pj.rel.det}) =
        Nat.card (dyadicCompRing j ⧸ Ideal.span {D.dyadicHiRingToComp j hj u}) *
          Nat.card (dyadicCompRing j ⧸ Ideal.span {D.dyadicHiRingToComp j hj θ}) := by
      rw [hdetj_eq]
      exact Ideal.natCard_quotient_span_singleton_mul (mem_nonZeroDivisors_of_ne_zero huj_ne) _
    have hcard_eq : Nat.card (dyadicCompRing j ⧸ Ideal.span {Pj.rel.det}) =
        Nat.card (dyadicCompRing j ⧸ Ideal.span {D.dyadicHiRingToComp j hj θ}) := by
      rw [← Pj.card_eq_of_isPrincipalIdealRing hdetj_ne, hcard_nabla]
    have hcard_pos : 0 < Nat.card (dyadicCompRing j ⧸ Ideal.span {D.dyadicHiRingToComp j hj θ}) := by
      rw [← hcard_nabla]
      exact Nat.card_pos
    have hcard_u : Nat.card (dyadicCompRing j ⧸ Ideal.span {D.dyadicHiRingToComp j hj u}) = 1 := by
      have hmul' := hcard_mul.symm.trans hcard_eq
      conv_rhs at hmul' => rw [← one_mul (Nat.card (dyadicCompRing j ⧸ Ideal.span {D.dyadicHiRingToComp j hj θ}))]
      exact Nat.eq_of_mul_eq_mul_right hcard_pos hmul'
    exact isUnit_of_natCard_quotient_span_eq_one hcard_u
  rw [P.fittingIdeal_eq, hu, Ideal.span_singleton_mul_right_unit hu_unit]

end EqualityRam

end Lib.BrumerStark.DyadicEq
