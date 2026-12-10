module

public import Lib.BrumerStark.DyadicRibet.Cor72AlgebraHelper1
public import Lib.BrumerStark.Interface.DyadicCongruenceDatum
import Lib.BrumerStark.Core.FittingBridge
import Lib.BrumerStark.DyadicRibet.Cor72AlgebraHelper2
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma

/-!
# Helper part 3 for `Cor72Algebra`
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative

namespace Lib.BrumerStark.DyadicRibet

namespace Cor72AlgebraHelper

section BaseChangeAndDescent

variable {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]

/-- `2` is a non-zerodivisor in `dyadicHiRingOver F H O₀ D.τ` for finite `ℤ_2`-DVR `O₀`. -/
theorem dyadicHiRingOver_two_mem_nonZeroDivisors (D : DyadicData F H) (O₀ : Type) [CommRing O₀]
    [IsDomain O₀] [IsDiscreteValuationRing O₀] [Algebra ℤ_[2] O₀] [Module.Finite ℤ_[2] O₀] :
    (2 : dyadicHiRingOver F H O₀ D.τ) ∈ nonZeroDivisors (dyadicHiRingOver F H O₀ D.τ) := by
  have := charZero_of_finite_dvr_padic O₀
  let G := H ≃ₐ[F] H
  let c := cmConjAut F H
  have hc_ne : c ≠ 1 := (D.hc 0).symm
  have hc_sq : c * c = 1 := cmConjAut_mul_self F H
  have htwo_minus : (2 : minusGroupRing O₀ G c) ∈ nonZeroDivisors (minusGroupRing O₀ G c) := by
    rw [mem_nonZeroDivisors_iff_left]
    intro x hx
    induction x using Submodule.Quotient.induction_on with | _ y =>
    change Ideal.Quotient.mk _ (2 * y) = 0 at hx
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
    rcases hx with ⟨z, hz⟩
    have hmul : (2 : MonoidAlgebra O₀ G) *
        (y * (MonoidAlgebra.single (1 : G) (1 : O₀) - MonoidAlgebra.single c (1 : O₀))) = 0 := by
      have hc0 : (MonoidAlgebra.single (1 : G) (1 : O₀) + MonoidAlgebra.single c (1 : O₀)) *
          (MonoidAlgebra.single (1 : G) (1 : O₀) - MonoidAlgebra.single c (1 : O₀)) = 0 := by
        rw [← sq_sub_sq, sq, sq, MonoidAlgebra.single_mul_single,
          MonoidAlgebra.single_mul_single, one_mul, one_mul, hc_sq, sub_self]
      calc (2 : MonoidAlgebra O₀ G) *
            (y * (MonoidAlgebra.single (1 : G) (1 : O₀) - MonoidAlgebra.single c (1 : O₀)))
          = (2 * y) * (MonoidAlgebra.single (1 : G) (1 : O₀) - MonoidAlgebra.single c (1 : O₀)) := by
            ring
        _ = z * ((MonoidAlgebra.single (1 : G) (1 : O₀) + MonoidAlgebra.single c (1 : O₀)) *
              (MonoidAlgebra.single (1 : G) (1 : O₀) - MonoidAlgebra.single c (1 : O₀))) := by
            rw [hz]; ring
        _ = 0 := by rw [hc0, mul_zero]
    have hyc : y * (MonoidAlgebra.single (1 : G) (1 : O₀) - MonoidAlgebra.single c (1 : O₀)) = 0 := by
      apply MonoidAlgebra.coeff_injective; ext g
      have hg := congrArg (fun f : MonoidAlgebra O₀ G ↦ f.coeff g) hmul
      rw [MonoidAlgebra.coeff_ofNat_mul, MonoidAlgebra.coeff_zero] at hg
      exact (mul_eq_zero.mp hg).resolve_left (by norm_num)
    have hcoeff : ∀ g : G, y.coeff g = y.coeff (g * c) := fun g ↦ by
      have hg := congrArg (fun f : MonoidAlgebra O₀ G ↦ f.coeff g) hyc
      simp only [mul_sub, MonoidAlgebra.coeff_sub_apply, MonoidAlgebra.coeff_mul_single_apply,
        mul_one, inv_one, inv_eq_of_mul_eq_one_right hc_sq, MonoidAlgebra.coeff_zero,
        Finsupp.coe_zero, Pi.zero_apply, sub_eq_zero] at hg
      exact hg
    classical
    let Q := G ⧸ Subgroup.zpowers c
    let w : MonoidAlgebra O₀ G := ∑ q : Q, MonoidAlgebra.single q.out (y.coeff q.out)
    have hwy : w * (MonoidAlgebra.single (1 : G) (1 : O₀) + MonoidAlgebra.single c (1 : O₀)) = y := by
      apply MonoidAlgebra.coeff_injective; ext g
      simp only [mul_add, MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
        Finset.sum_mul, MonoidAlgebra.coeff_sum, MonoidAlgebra.single_mul_single, mul_one,
        MonoidAlgebra.coeff_single, w]
      let q₀ : Q := QuotientGroup.mk g
      have hq₀_mem : q₀.out = g ∨ q₀.out = g * c := by
        have hmk : QuotientGroup.mk q₀.out = QuotientGroup.mk g := QuotientGroup.out_eq' q₀
        rw [QuotientGroup.eq, Subgroup.mem_zpowers_iff] at hmk
        obtain ⟨k, hk⟩ := hmk
        have hcsq : c ^ (2 : ℤ) = 1 := by
          rw [show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, sq, hc_sq]
        have hmod : c ^ k = 1 ∨ c ^ k = c := by
          rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
          · left; rw [zpow_mul, hcsq, one_zpow]
          · right; rw [zpow_add, zpow_mul, hcsq, one_zpow, one_mul, zpow_one]
        rcases hmod with h1 | hc1
        · left
          rw [h1] at hk
          have := congrArg (q₀.out * ·) hk
          simpa using this
        · right
          rw [hc1] at hk
          have h1 := congrArg (q₀.out * ·) hk
          simp only [mul_inv_cancel_left] at h1
          have h2 := congrArg (· * c) h1
          simpa [mul_assoc, hc_sq] using h2
      have hne_gc : g ≠ g * c := fun h ↦
        hc_ne (mul_left_cancel (show g * 1 = g * c by simpa using h)).symm
      have huniq : ∀ q : Q, (q.out = g ∨ q.out = g * c) → q = q₀ := fun q hq ↦ by
        have hmk : (QuotientGroup.mk q.out : Q) = QuotientGroup.mk g := by
          rcases hq with h1 | h2
          · rw [h1]
          · rw [h2, QuotientGroup.mk_mul,
              (QuotientGroup.eq_one_iff c).mpr (Subgroup.mem_zpowers c), mul_one]
        simpa [q₀] using (QuotientGroup.out_eq' q).symm.trans hmk
      have hs1 : (∑ q : Q, (Finsupp.single q.out (y.coeff q.out)) g) =
          if q₀.out = g then y.coeff q₀.out else 0 := by
        simp only [Finsupp.single_apply]
        exact Finset.sum_eq_single q₀
          (fun q _ hq ↦ by simp only [show q.out ≠ g from fun h ↦ hq (huniq q (.inl h)), ↓reduceIte])
          (fun h ↦ absurd (Finset.mem_univ q₀) h)
      have hs2 : (∑ q : Q, (Finsupp.single (q.out * c) (y.coeff q.out)) g) =
          if q₀.out = g * c then y.coeff q₀.out else 0 := by
        simp only [Finsupp.single_apply]
        have heq : ∀ q : Q, (q.out * c = g) ↔ (q.out = g * c) := fun q ↦
          ⟨fun h ↦ by rw [← h, mul_assoc, hc_sq, mul_one],
           fun h ↦ by rw [h, mul_assoc, hc_sq, mul_one]⟩
        simp_rw [heq]
        exact Finset.sum_eq_single q₀
          (fun q _ hq ↦ by simp only [show q.out ≠ g * c from fun h ↦ hq (huniq q (.inr h)), ↓reduceIte])
          (fun h ↦ absurd (Finset.mem_univ q₀) h)
      simp only [Finset.sum_apply']
      rw [hs1, hs2]
      rcases hq₀_mem with h1 | h2
      · simp only [h1, ↓reduceIte, hne_gc, add_zero]
      · simp only [h2, ↓reduceIte, hne_gc.symm, zero_add, ← hcoeff g]
    rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
    exact ⟨w, by rw [mul_comm, hwy]⟩
  rw [mem_nonZeroDivisors_iff_left]
  intro r hr
  induction r using Submodule.Quotient.induction_on with | _ x =>
  change Ideal.Quotient.mk _ (2 * x) = 0 at hr
  rw [Ideal.Quotient.eq_zero_iff_mem] at hr
  have hx0 : algebraMap (MonoidAlgebra ℤ G) (minusGroupRing O₀ G c)
      (MonoidAlgebra.single D.τ (1 : ℤ) - 1) * (2 * x) = 0 := hr
  have h2 : (2 : minusGroupRing O₀ G c) * (algebraMap (MonoidAlgebra ℤ G) (minusGroupRing O₀ G c)
      (MonoidAlgebra.single D.τ (1 : ℤ) - 1) * x) = 0 := by
    rw [← mul_assoc, mul_comm (2 : minusGroupRing O₀ G c), mul_assoc, hx0]
  have htx : algebraMap (MonoidAlgebra ℤ G) (minusGroupRing O₀ G c)
      (MonoidAlgebra.single D.τ (1 : ℤ) - 1) * x = 0 :=
    (mem_nonZeroDivisors_iff_left.mp htwo_minus) _ h2
  exact (Submodule.Quotient.mk_eq_zero _).mpr htx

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
        x ∈ Ideal.span {θ} := by
  obtain ⟨u, hu_eq, hu_unit⟩ := hunit
  let e := dyadicHiRingInvolution F H ℤ_[2] D.τ
  refine ⟨e u, ?_, fun x _ ↦ ?_⟩
  · have h := congrArg e hu_eq
    rw [map_mul, map_pow, map_ofNat, dyadicHiRingInvolution_algebraMap] at h
    exact h
  · have hθ_unit : IsUnit (e u) := hu_unit.map e.toRingHom
    rw [Ideal.span_singleton_eq_top.mpr hθ_unit]
    exact Submodule.mem_top

lemma dyadicHiRingBaseChangeHom_algebraMap (O : Type) [CommRing O] [Algebra ℤ_[2] O]
    (τ : H ≃ₐ[F] H) (z : MonoidAlgebra ℤ (H ≃ₐ[F] H)) :
    dyadicHiRingBaseChangeHom (F := F) (H := H) O τ
        (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (dyadicHiRing F H τ) z) =
      algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (dyadicHiRingOver F H O τ) z := by
  change Ideal.Quotient.mk _ (minusGroupRingBaseChangeHom (F := F) (H := H) O
    (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H))
      (minusGroupRing ℤ_[2] (H ≃ₐ[F] H) (cmConjAut F H)) z)) = _
  rw [minusGroupRingBaseChangeHom_algebraMap]
  rfl

lemma dyadicHiRingInvolution_baseChange (O : Type) [CommRing O] [Algebra ℤ_[2] O]
    (τ : H ≃ₐ[F] H) (r : dyadicHiRing F H τ) :
    dyadicHiRingInvolution F H O τ (dyadicHiRingBaseChangeHom (F := F) (H := H) O τ r) =
      dyadicHiRingBaseChangeHom (F := F) (H := H) O τ
        (dyadicHiRingInvolution F H ℤ_[2] τ r) := by
  induction r using Submodule.Quotient.induction_on with | _ r =>
  induction r using Submodule.Quotient.induction_on with | _ r =>
  change (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (groupRingInvolution O (H ≃ₐ[F] H)
      (monoidAlgebraBaseChangeHom (F := F) (H := H) O r))) : dyadicHiRingOver F H O τ) =
    Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (monoidAlgebraBaseChangeHom (F := F) (H := H) O
      (groupRingInvolution ℤ_[2] (H ≃ₐ[F] H) r)))
  congr 2
  induction r using MonoidAlgebra.induction_on with
  | of g =>
    rw [MonoidAlgebra.of_apply, monoidAlgebraBaseChangeHom_single, map_one,
      groupRingInvolution_single, groupRingInvolution_single, monoidAlgebraBaseChangeHom_single,
      map_one]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | smul a x hx =>
    have alg_single : ∀ {R : Type} [CommRing R] (u : R),
        algebraMap R (MonoidAlgebra R (H ≃ₐ[F] H)) u = MonoidAlgebra.single 1 u := fun u ↦ by
      rw [Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def, MonoidAlgebra.smul_single,
        smul_eq_mul, mul_one]
    have h1 : groupRingInvolution ℤ_[2] (H ≃ₐ[F] H)
        (algebraMap ℤ_[2] (MonoidAlgebra ℤ_[2] (H ≃ₐ[F] H)) a) =
        algebraMap ℤ_[2] (MonoidAlgebra ℤ_[2] (H ≃ₐ[F] H)) a := by
      rw [alg_single, groupRingInvolution_single, inv_one]
    have h2 : groupRingInvolution O (H ≃ₐ[F] H)
        (algebraMap O (MonoidAlgebra O (H ≃ₐ[F] H)) (algebraMap ℤ_[2] O a)) =
        algebraMap O (MonoidAlgebra O (H ≃ₐ[F] H)) (algebraMap ℤ_[2] O a) := by
      rw [alg_single, groupRingInvolution_single, inv_one]
    have hbc : monoidAlgebraBaseChangeHom (F := F) (H := H) O
        (algebraMap ℤ_[2] (MonoidAlgebra ℤ_[2] (H ≃ₐ[F] H)) a) =
        algebraMap O (MonoidAlgebra O (H ≃ₐ[F] H)) (algebraMap ℤ_[2] O a) := by
      rw [alg_single, alg_single, monoidAlgebraBaseChangeHom_single]
    rw [Algebra.smul_def, map_mul, map_mul, hbc, h2, hx, map_mul, h1, map_mul, hbc]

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
        x ∈ Ideal.span {θ} := by
  have := E.finiteO
  let Rhi := dyadicHiRing F H D.τ
  let RO := dyadicHiRingOver F H E.O₀ D.τ
  let ι := dyadicHiRingBaseChangeHom (F := F) (H := H) E.O₀ D.τ
  let _ : Algebra Rhi RO := ι.toAlgebra
  have _ : IsScalarTower (MonoidAlgebra ℤ (H ≃ₐ[F] H)) Rhi RO :=
    IsScalarTower.of_algebraMap_eq fun z ↦
      (dyadicHiRingBaseChangeHom_algebraMap (F := F) (H := H) E.O₀ D.τ z).symm
  obtain ⟨ret, hret⟩ := dyadicHiRing_exists_retraction D E.O₀
  let θ₀ : Rhi := ret E.x
  let e := dyadicHiRingInvolution F H ℤ_[2] D.τ
  have hθ₀_eq : (2 : Rhi) ^ Module.finrank ℚ F * θ₀ =
      algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) Rhi Θ_sharp := by
    calc (2 : Rhi) ^ Module.finrank ℚ F * ret E.x
        = ret ((2 : Rhi) ^ Module.finrank ℚ F • E.x) := by
          rw [ret.map_smul, smul_eq_mul]
      _ = ret ((2 : RO) ^ Module.finrank ℚ F * E.x) := by
          congr 1; rw [Algebra.smul_def]; simp [map_pow, map_ofNat]
      _ = ret (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) RO Θ_sharp) := by
          rw [E.two_pow_mul_x]
      _ = ret (ι (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) Rhi Θ_sharp)) := by
          rw [dyadicHiRingBaseChangeHom_algebraMap]
      _ = algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) Rhi Θ_sharp := hret _
  have hι_θ₀ : ι θ₀ = E.x := by
    have hmul : (2 : RO) ^ Module.finrank ℚ F * (ι θ₀ - E.x) = 0 := by
      rw [mul_sub, ← map_ofNat ι, ← map_pow ι, ← map_mul, hθ₀_eq,
        dyadicHiRingBaseChangeHom_algebraMap, ← E.two_pow_mul_x, map_pow, map_ofNat, sub_self]
    have h2pow : (2 : RO) ^ Module.finrank ℚ F ∈ nonZeroDivisors RO :=
      Submonoid.pow_mem (nonZeroDivisors RO)
        (dyadicHiRingOver_two_mem_nonZeroDivisors D E.O₀) _
    exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff_left.mp h2pow) _ hmul)
  refine ⟨e θ₀, ?_, fun x hx ↦ ?_⟩
  · have h := congrArg e hθ₀_eq
    rw [map_mul, map_pow, map_ofNat, dyadicHiRingInvolution_algebraMap] at h
    exact h
  · have := RW.finite
    have hx' : MemFittingIdealZero RO (RO ⊗[Rhi] (Rhi ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] RW.Nabla))
        (ι x) := memFittingIdealZero_baseChange hx
    let equiv := TensorProduct.AlgebraTensorModule.cancelBaseChange
      (MonoidAlgebra ℤ (H ≃ₐ[F] H)) Rhi RO RO RW.Nabla
    have hx'' : MemFittingIdealZero RO (RO ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] RW.Nabla) (ι x) :=
      memFittingIdealZero_congr equiv hx'
    have hmem := hO₀ (ι x) hx''
    rw [dyadicHiRingInvolution_baseChange, Ideal.mem_span_singleton] at hmem
    rcases hmem with ⟨c, hc⟩
    have hsharp : e x = θ₀ * ret c := by
      calc e x = ret (ι (e x)) := (hret _).symm
        _ = ret (E.x * c) := by rw [hc]
        _ = ret (θ₀ • c) := by rw [Algebra.smul_def, ← hι_θ₀]; rfl
        _ = θ₀ • ret c := ret.map_smul _ _
        _ = θ₀ * ret c := smul_eq_mul _ _
    have hx_eq : x = e θ₀ * e (ret c) := by
      have h := congrArg e hsharp
      rw [dyadicHiRingInvolution_symm_eq_self, map_mul] at h
      exact h
    exact Ideal.mem_span_singleton.mpr ⟨e (ret c), hx_eq⟩

end BaseChangeAndDescent

end Cor72AlgebraHelper

end Lib.BrumerStark.DyadicRibet
