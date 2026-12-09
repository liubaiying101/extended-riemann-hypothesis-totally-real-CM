module

public import Lib.BrumerStark.Statement.DyadicTarget
import Lib.BrumerStark.GroupRingForms.DyadicRingPropsHelper
import Lib.BrumerStark.GroupRingForms.PadicComplexEmb
import Lib.BrumerStark.Ribet.NonZeroDivisor
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# Algebraic Properties of the Dyadic High Ring `dyadicHiRingOver F H O₀ D.τ`

Provides the base-change homomorphism `dyadicHiRingBaseChange : dyadicHiRing F H D.τ →ₐ[ℤ_[2]]
dyadicHiRingOver F H O₀ D.τ` and establishes finiteness, `O₀`-torsion-freeness, reducedness,
locality, `ℂ`-point separation, and non-zerodivisor / non-unit transfer along base change.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra nonZeroDivisors IsMulCommutative

namespace Lib.BrumerStark

section DyadicRingProps

variable {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]

/-- Auxiliary `ℤ_[2]`-algebra homomorphism `minusGroupRing ℤ_[2] G c →ₐ[ℤ_[2]] minusGroupRing O₀ G c`. -/
def minusGroupRingBaseChange (O₀ : Type) [CommRing O₀] [Algebra ℤ_[2] O₀] :
    minusGroupRing ℤ_[2] (H ≃ₐ[F] H) (cmConjAut F H) →ₐ[ℤ_[2]]
      minusGroupRing O₀ (H ≃ₐ[F] H) (cmConjAut F H) :=
  let toM : MonoidAlgebra ℤ_[2] (H ≃ₐ[F] H) →ₐ[ℤ_[2]]
      minusGroupRing O₀ (H ≃ₐ[F] H) (cmConjAut F H) :=
    MonoidAlgebra.lift ℤ_[2] (minusGroupRing O₀ (H ≃ₐ[F] H) (cmConjAut F H)) (H ≃ₐ[F] H)
      ((Ideal.Quotient.mk _).toMonoidHom.comp (MonoidAlgebra.of O₀ (H ≃ₐ[F] H)))
  Ideal.Quotient.liftₐ _ toM fun a ha ↦ by
    rw [Ideal.mem_span_singleton] at ha
    obtain ⟨b, rfl⟩ := ha
    rw [map_mul, map_add]
    have h0 : toM (MonoidAlgebra.single (1 : H ≃ₐ[F] H) (1 : ℤ_[2])) +
        toM (MonoidAlgebra.single (cmConjAut F H) (1 : ℤ_[2])) = 0 := by
      simp only [toM, MonoidAlgebra.lift_single, MonoidHom.comp_apply, RingHom.toMonoidHom_eq_coe,
        MonoidHom.coe_ofClass, MonoidAlgebra.of_apply, one_smul]
      rw [← map_add, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span rfl
    rw [h0, zero_mul]

private theorem minusGroupRingBaseChange_algebraMap (O₀ : Type) [CommRing O₀] [Algebra ℤ_[2] O₀]
    (z : MonoidAlgebra ℤ (H ≃ₐ[F] H)) :
    minusGroupRingBaseChange (F := F) (H := H) O₀
        (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H))
          (minusGroupRing ℤ_[2] (H ≃ₐ[F] H) (cmConjAut F H)) z) =
      algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H))
        (minusGroupRing O₀ (H ≃ₐ[F] H) (cmConjAut F H)) z := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single g n =>
    rw [IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ (H ≃ₐ[F] H))
          (MonoidAlgebra ℤ_[2] (H ≃ₐ[F] H))
          (minusGroupRing ℤ_[2] (H ≃ₐ[F] H) (cmConjAut F H)),
        IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ (H ≃ₐ[F] H))
          (MonoidAlgebra O₀ (H ≃ₐ[F] H))
          (minusGroupRing O₀ (H ≃ₐ[F] H) (cmConjAut F H))]
    simp only [MonoidAlgebra.algebraMap_def, MonoidAlgebra.mapRingHom_single,
      Ideal.Quotient.algebraMap_eq, eq_intCast]
    change MonoidAlgebra.lift ℤ_[2] (minusGroupRing O₀ (H ≃ₐ[F] H) (cmConjAut F H)) (H ≃ₐ[F] H)
      ((Ideal.Quotient.mk _).toMonoidHom.comp (MonoidAlgebra.of O₀ (H ≃ₐ[F] H)))
      (MonoidAlgebra.single g (n : ℤ_[2])) = _
    rw [MonoidAlgebra.lift_single]
    change (n : ℤ_[2]) • Ideal.Quotient.mk _ (MonoidAlgebra.single g (1 : O₀)) = _
    let mkO : MonoidAlgebra O₀ (H ≃ₐ[F] H) →+* minusGroupRing O₀ (H ≃ₐ[F] H) (cmConjAut F H) :=
      Ideal.Quotient.mk _
    rw [Algebra.smul_def, map_intCast]
    change (n : minusGroupRing O₀ (H ≃ₐ[F] H) (cmConjAut F H)) * mkO (MonoidAlgebra.single g 1) =
      mkO (MonoidAlgebra.single g (n : O₀))
    rw [← map_intCast mkO n, ← map_mul, MonoidAlgebra.intCast_def, MonoidAlgebra.single_mul_single,
      one_mul, mul_one]

/-- Canonical `ℤ_[2]`-algebra base-change map `dyadicHiRing F H τ →ₐ[ℤ_[2]] dyadicHiRingOver F H O₀ τ`. -/
def dyadicHiRingBaseChange (O₀ : Type) [CommRing O₀] [Algebra ℤ_[2] O₀] (τ : H ≃ₐ[F] H) :
    dyadicHiRing F H τ →ₐ[ℤ_[2]] dyadicHiRingOver F H O₀ τ :=
  Ideal.Quotient.liftₐ _
    ((Ideal.Quotient.mkₐ ℤ_[2] _).comp (minusGroupRingBaseChange (F := F) (H := H) O₀))
    fun a ha ↦ by
      change Ideal.Quotient.mk _ (minusGroupRingBaseChange (F := F) (H := H) O₀ a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      change algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H))
          (minusGroupRing O₀ (H ≃ₐ[F] H) (cmConjAut F H)) (MonoidAlgebra.single τ (1 : ℤ) - 1) *
        minusGroupRingBaseChange (F := F) (H := H) O₀ a = 0
      have ha' : algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H))
          (minusGroupRing ℤ_[2] (H ≃ₐ[F] H) (cmConjAut F H)) (MonoidAlgebra.single τ (1 : ℤ) - 1) *
          a = 0 := ha
      rw [← minusGroupRingBaseChange_algebraMap O₀, ← map_mul, ha', map_zero]

/-- `dyadicHiRingBaseChange` commutes with `algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H))`. -/
theorem dyadicHiRingBaseChange_algebraMap (O₀ : Type) [CommRing O₀] [Algebra ℤ_[2] O₀]
    (τ : H ≃ₐ[F] H) (z : MonoidAlgebra ℤ (H ≃ₐ[F] H)) :
    dyadicHiRingBaseChange (F := F) (H := H) O₀ τ
        (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (dyadicHiRing F H τ) z) =
      algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (dyadicHiRingOver F H O₀ τ) z := by
  rw [IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ (H ≃ₐ[F] H))
        (minusGroupRing ℤ_[2] (H ≃ₐ[F] H) (cmConjAut F H)) (dyadicHiRing F H τ),
      IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ (H ≃ₐ[F] H))
        (minusGroupRing O₀ (H ≃ₐ[F] H) (cmConjAut F H)) (dyadicHiRingOver F H O₀ τ)]
  change Ideal.Quotient.mk _ (minusGroupRingBaseChange (F := F) (H := H) O₀
      (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H))
        (minusGroupRing ℤ_[2] (H ≃ₐ[F] H) (cmConjAut F H)) z)) =
    Ideal.Quotient.mk _ (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H))
      (minusGroupRing O₀ (H ≃ₐ[F] H) (cmConjAut F H)) z)
  rw [minusGroupRingBaseChange_algebraMap]

/-- `dyadicHiRingOver F H O₀ τ` is a finite `O₀`-module.

Proof sketch: quotient of `MonoidAlgebra O₀ (H ≃ₐ[F] H)`, which is finite free over `O₀`. -/
theorem moduleFinite_dyadicHiRingOver_O (O₀ : Type) [CommRing O₀] (τ : H ≃ₐ[F] H) :
    Module.Finite O₀ (dyadicHiRingOver F H O₀ τ) := by
  let _ := Fintype.ofFinite (H ≃ₐ[F] H)
  have : Module.Finite O₀ (MonoidAlgebra O₀ (H ≃ₐ[F] H)) :=
    Module.Finite.of_basis (MonoidAlgebra.basis (H ≃ₐ[F] H) O₀)
  have : Module.Finite O₀ (minusGroupRing O₀ (H ≃ₐ[F] H) (cmConjAut F H)) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ O₀ _).toLinearMap Ideal.Quotient.mk_surjective
  exact Module.Finite.of_surjective (Ideal.Quotient.mkₐ O₀ _).toLinearMap Ideal.Quotient.mk_surjective

/-- `dyadicHiRingOver F H O₀ τ` is a finite `ℤ_[2]`-module when `O₀` is finite over `ℤ_[2]`. -/
theorem moduleFinite_dyadicHiRingOver_padicInt (O₀ : Type) [CommRing O₀] [Algebra ℤ_[2] O₀]
    [Module.Finite ℤ_[2] O₀] (τ : H ≃ₐ[F] H) :
    Module.Finite ℤ_[2] (dyadicHiRingOver F H O₀ τ) := by
  have : Module.Finite O₀ (dyadicHiRingOver F H O₀ τ) :=
    moduleFinite_dyadicHiRingOver_O (F := F) (H := H) O₀ τ
  exact Module.Finite.trans O₀ (dyadicHiRingOver F H O₀ τ)

/-- `ℂ`-points separate elements of `dyadicHiRingOver F H O₀ D.τ`.

Proof sketch: let `Kbar := AlgebraicClosure (FractionRing O₀)` and identify
`minusGroupRing O₀ G c ≃ₐ[O₀] MonoidAlgebra O₀ (Multiplicative (ZMod (2 ^ D.gammaExp)))` via
`D.galEquivProd`. `Set.jointEval` embeds `minusGroupRing O₀ G c` into `(Ψ_odd → Kbar)`, and
`annihilatorIdeal (τ - 1)` is the kernel of evaluation on `Ψ_hi := {ψ ∈ Ψ_odd | ψ(τ) ≠ 1}`, giving
an injective `O₀`-algebra hom `dyadicHiRingOver F H O₀ D.τ →ₐ[O₀] (Ψ_hi → Kbar)`. Compose with
`nonempty_algClosure_fractionRing_ringEquiv_complex O₀`. -/
theorem complex_separates_dyadicHiRingOver (D : DyadicData F H) (O₀ : Type) [CommRing O₀]
    [IsDomain O₀] [IsDiscreteValuationRing O₀] [Algebra ℤ_[2] O₀] [Module.Finite ℤ_[2] O₀] :
    ∀ a : dyadicHiRingOver F H O₀ D.τ,
      (∀ φ : dyadicHiRingOver F H O₀ D.τ →+* ℂ, φ a = 0) → a = 0 := by
  obtain ⟨I, f, hf_inj, _⟩ := exists_inj_dyadicHiRingOver D O₀
  obtain ⟨eℂ⟩ := nonempty_algClosure_fractionRing_ringEquiv_complex (p := 2) O₀
  intro a ha
  apply hf_inj
  rw [map_zero]
  ext i
  exact eℂ.injective <| (ha (eℂ.toRingHom.comp ((Pi.evalRingHom _ i).comp f))).trans (map_zero eℂ).symm

/-- `dyadicHiRingOver F H O₀ D.τ` is reduced. -/
theorem isReduced_dyadicHiRingOver (D : DyadicData F H) (O₀ : Type) [CommRing O₀]
    [IsDomain O₀] [IsDiscreteValuationRing O₀] [Algebra ℤ_[2] O₀] [Module.Finite ℤ_[2] O₀] :
    IsReduced (dyadicHiRingOver F H O₀ D.τ) := by
  refine ⟨fun a ⟨k, hk⟩ ↦ complex_separates_dyadicHiRingOver D O₀ a fun φ ↦ ?_⟩
  have h0 : φ a ^ k = 0 := by rw [← map_pow, hk, map_zero]
  exact IsReduced.eq_zero (φ a) ⟨k, h0⟩

/-- `dyadicHiRingOver F H O₀ D.τ` is `O₀`-torsion-free.

Proof sketch: from the injective `O₀`-algebra map `dyadicHiRingOver F H O₀ D.τ ↪ (Ψ_hi → Kbar)`
(since `O₀` is a domain injecting into `Kbar`). -/
theorem isTorsionFree_dyadicHiRingOver_O (D : DyadicData F H) (O₀ : Type) [CommRing O₀]
    [IsDomain O₀] [IsDiscreteValuationRing O₀] [Algebra ℤ_[2] O₀] [Module.Finite ℤ_[2] O₀] :
    Module.IsTorsionFree O₀ (dyadicHiRingOver F H O₀ D.τ) := by
  obtain ⟨I, f, hf_inj, hf_alg⟩ := exists_inj_dyadicHiRingOver D O₀
  refine ⟨fun {a} ha x y hxy ↦ hf_inj <| funext fun i ↦ ?_⟩
  have h1 := congrArg (fun z ↦ f z i) hxy
  dsimp only at h1
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, Pi.mul_apply, Pi.mul_apply,
    hf_alg a i] at h1
  have ha0 : algebraMap (FractionRing O₀) (AlgebraicClosure (FractionRing O₀))
      (algebraMap O₀ (FractionRing O₀) a) ≠ 0 := fun h0 ↦ ha.ne_zero <|
    (map_eq_zero_iff (algebraMap O₀ (FractionRing O₀)) (IsFractionRing.injective O₀ _)).mp
      ((map_eq_zero_iff (algebraMap (FractionRing O₀) _) (algebraMap (FractionRing O₀) _).injective).mp h0)
  exact mul_left_cancel₀ ha0 h1

/-- When `dyadicHiRingOver F H O₀ D.τ` is nontrivial, it is a local ring.

Proof sketch: `MonoidAlgebra O₀ (H ≃ₐ[F] H)` is local by `isLocalRing_monoidAlgebra_of_isPGroup`
using `D.hG_two`, and `dyadicHiRingOver F H O₀ D.τ` is a nontrivial quotient of it; apply
`isLocalRing_quotient_of_isLocalRing` twice. -/
theorem isLocalRing_dyadicHiRingOver (D : DyadicData F H) (O₀ : Type) [CommRing O₀]
    [IsDomain O₀] [IsDiscreteValuationRing O₀] [Algebra ℤ_[2] O₀] [Module.Finite ℤ_[2] O₀]
    [Nontrivial (dyadicHiRingOver F H O₀ D.τ)] :
    IsLocalRing (dyadicHiRingOver F H O₀ D.τ) := by
  have : IsLocalRing (MonoidAlgebra O₀ (H ≃ₐ[F] H)) :=
    isLocalRing_monoidAlgebra_of_isPGroup O₀ (H ≃ₐ[F] H) D.hG_two
  let I := annihilatorIdeal (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H))
    (minusGroupRing O₀ (H ≃ₐ[F] H) (cmConjAut F H)) (MonoidAlgebra.single D.τ (1 : ℤ) - 1))
  have : Nontrivial (minusGroupRing O₀ (H ≃ₐ[F] H) (cmConjAut F H)) :=
    RingHom.domain_nontrivial (Ideal.Quotient.mk I)
  have : IsLocalRing (minusGroupRing O₀ (H ≃ₐ[F] H) (cmConjAut F H)) :=
    isLocalRing_quotient_of_isLocalRing _
  exact isLocalRing_quotient_of_isLocalRing _

/-- `dyadicHiRingBaseChange` preserves non-zerodivisors and reflects units.

Proof sketch: via the compatible embeddings `dyadicHiRing ↪ (Ψ_hi → Kbar)` and
`dyadicHiRingOver ↪ (Ψ_hi → Kbar)`: an element is a non-zerodivisor iff all its `Ψ_hi`-coordinates
are nonzero (using that `dyadicHiRing` has finite index in `∏ R_{Φ_j}` or directly via the
injective `ℤ_[2]`-algebra embedding `dyadicHiRing ↪ dyadicHiRingOver`). For unit reflection:
`dyadicHiRingBaseChange` is injective (since `ℤ_[2] → O₀` is injective) and finite/integral, so
any non-unit `x₀` lies in a maximal ideal `𝔪` of `dyadicHiRing`, which is lain over by a prime
ideal of `dyadicHiRingOver` (`Ideal.exists_ideal_over_maximal_of_isIntegral`). -/
theorem dyadicHiRingBaseChange_nzd_and_not_isUnit (D : DyadicData F H) (O₀ : Type) [CommRing O₀]
    [IsDomain O₀] [IsDiscreteValuationRing O₀] [Algebra ℤ_[2] O₀] [Module.Finite ℤ_[2] O₀]
    {x₀ : dyadicHiRing F H D.τ} (hnzd : x₀ ∈ (dyadicHiRing F H D.τ)⁰) (hnu : ¬ IsUnit x₀) :
    dyadicHiRingBaseChange (F := F) (H := H) O₀ D.τ x₀ ∈ (dyadicHiRingOver F H O₀ D.τ)⁰ ∧
      ¬ IsUnit (dyadicHiRingBaseChange (F := F) (H := H) O₀ D.τ x₀) := by
  have hinjO : Function.Injective (algebraMap ℤ_[2] O₀) :=
    Ribet.algebraMap_padicInt_injective_of_dvr
  have htfO : Module.IsTorsionFree ℤ_[2] O₀ := ⟨fun {a} ha b c hbc ↦ by
    have hbc' : algebraMap ℤ_[2] O₀ a * b = algebraMap ℤ_[2] O₀ a * c := by
      simpa [Algebra.smul_def] using hbc
    exact mul_left_cancel₀ (fun h0 ↦ ha.ne_zero (hinjO (h0.trans (map_zero _).symm))) hbc'⟩
  obtain ⟨n, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ_[2]) (M := O₀)
  let G := H ≃ₐ[F] H
  let ιG : MonoidAlgebra ℤ_[2] G →+* MonoidAlgebra O₀ G :=
    MonoidAlgebra.mapRingHom G (algebraMap ℤ_[2] O₀)
  obtain ⟨πM, hπM_single, hπM_mul, hπM_sum⟩ := exists_monoidAlgebra_coordProj (G := G) b
  let c₀ : MonoidAlgebra ℤ_[2] G :=
    MonoidAlgebra.single (1 : G) (1 : ℤ_[2]) + MonoidAlgebra.single (cmConjAut F H) 1
  let cO : MonoidAlgebra O₀ G :=
    MonoidAlgebra.single (1 : G) (1 : O₀) + MonoidAlgebra.single (cmConjAut F H) 1
  have hιG_c : ιG c₀ = cO := by
    simp [c₀, cO, ιG, MonoidAlgebra.mapRingHom_single]
  let πMinus (i : Fin n) : minusGroupRing O₀ G (cmConjAut F H) →+
      minusGroupRing ℤ_[2] G (cmConjAut F H) :=
    QuotientAddGroup.lift _ ((Ideal.Quotient.mk _).toAddMonoidHom.comp (πM i)) fun x hx ↦ by
      change x ∈ Ideal.span {cO} at hx
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
      rw [← hιG_c, AddMonoidHom.mem_ker, AddMonoidHom.comp_apply,
        RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, hπM_mul, map_mul]
      have hc : Ideal.Quotient.mk (Ideal.span {c₀}) c₀ = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      rw [hc, zero_mul]
  have hbc_mk : ∀ r' : MonoidAlgebra ℤ_[2] G,
      minusGroupRingBaseChange (F := F) (H := H) O₀ (Ideal.Quotient.mk _ r') =
        Ideal.Quotient.mk _ (ιG r') := fun r' ↦ by
    induction r' using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single g a =>
      dsimp only [minusGroupRingBaseChange]
      erw [Ideal.Quotient.lift_mk]
      change MonoidAlgebra.lift ℤ_[2] _ G _ (MonoidAlgebra.single g a) = _
      rw [MonoidAlgebra.lift_single]
      simp only [MonoidHom.comp_apply, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
        ιG, MonoidAlgebra.mapRingHom_single]
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℤ_[2] O₀
        (minusGroupRing O₀ G (cmConjAut F H)),
        IsScalarTower.algebraMap_apply O₀ (MonoidAlgebra O₀ G)
        (minusGroupRing O₀ G (cmConjAut F H)),
        Ideal.Quotient.algebraMap_eq, Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def,
        MonoidAlgebra.smul_single, MonoidAlgebra.of_apply, smul_eq_mul, mul_one,
        ← map_mul, MonoidAlgebra.single_mul_single, one_mul, mul_one]
  have hπMinus_mul : ∀ (i : Fin n) (r : minusGroupRing ℤ_[2] G (cmConjAut F H))
      (x : minusGroupRing O₀ G (cmConjAut F H)),
      πMinus i (minusGroupRingBaseChange O₀ r * x) = r * πMinus i x := by
    intro i r x
    obtain ⟨r', rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨x', rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hbc_mk, ← map_mul]
    change Ideal.Quotient.mk _ (πM i (ιG r' * x')) =
      Ideal.Quotient.mk _ r' * Ideal.Quotient.mk _ (πM i x')
    rw [hπM_mul, map_mul]
  let tℤ : minusGroupRing ℤ_[2] G (cmConjAut F H) :=
    algebraMap (MonoidAlgebra ℤ G) _ (MonoidAlgebra.single D.τ (1 : ℤ) - 1)
  let tO : minusGroupRing O₀ G (cmConjAut F H) :=
    algebraMap (MonoidAlgebra ℤ G) _ (MonoidAlgebra.single D.τ (1 : ℤ) - 1)
  have htO : minusGroupRingBaseChange (F := F) (H := H) O₀ tℤ = tO :=
    minusGroupRingBaseChange_algebraMap O₀ _
  let πHi (i : Fin n) : dyadicHiRingOver F H O₀ D.τ →+ dyadicHiRing F H D.τ :=
    QuotientAddGroup.lift _ ((Ideal.Quotient.mk _).toAddMonoidHom.comp (πMinus i)) fun x hx ↦ by
      change tO * x = 0 at hx
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, RingHom.toAddMonoidHom_eq_coe,
        AddMonoidHom.coe_ofClass, Ideal.Quotient.eq_zero_iff_mem]
      change tℤ * πMinus i x = 0
      rw [← hπMinus_mul, htO, hx, map_zero]
  have hπHi_mul : ∀ (i : Fin n) (r : dyadicHiRing F H D.τ) (x : dyadicHiRingOver F H O₀ D.τ),
      πHi i (dyadicHiRingBaseChange O₀ D.τ r * x) = r * πHi i x := by
    intro i r x
    obtain ⟨r', rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨x', rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk _ (πMinus i (minusGroupRingBaseChange O₀ r' * x')) =
      Ideal.Quotient.mk _ r' * Ideal.Quotient.mk _ (πMinus i x')
    rw [hπMinus_mul, map_mul]
  have hπHi_sum : ∀ x : dyadicHiRingOver F H O₀ D.τ,
      (∑ i : Fin n, b i • dyadicHiRingBaseChange O₀ D.τ (πHi i x)) = x := by
    intro x
    obtain ⟨x', rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x'
    have h1 : ∀ i : Fin n, dyadicHiRingBaseChange (F := F) (H := H) O₀ D.τ
        (πHi i (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ z))) =
        Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (ιG (πM i z))) := fun i ↦ by
      change Ideal.Quotient.mk _ (minusGroupRingBaseChange O₀ (Ideal.Quotient.mk _ (πM i z))) = _
      rw [hbc_mk]
    simp_rw [h1]
    have h2 : (∑ i : Fin n, b i • Ideal.Quotient.mk (annihilatorIdeal tO)
        (Ideal.Quotient.mk _ (ιG (πM i z)))) =
        Ideal.Quotient.mk (annihilatorIdeal tO) (Ideal.Quotient.mk _ (∑ i : Fin n, b i • ιG (πM i z))) := by
      rw [← Ideal.Quotient.mkₐ_eq_mk O₀ (annihilatorIdeal tO)]
      simp_rw [← Ideal.Quotient.mkₐ_eq_mk O₀ (Ideal.span _), ← map_smul, ← map_sum]
    rw [h2, hπM_sum]
  have hy_nzd : dyadicHiRingBaseChange (F := F) (H := H) O₀ D.τ x₀ ∈
      (dyadicHiRingOver F H O₀ D.τ)⁰ := by
    rw [mem_nonZeroDivisors_iff]
    refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · have h0 : ∀ i : Fin n, x₀ * πHi i y = 0 := fun i ↦ by rw [← hπHi_mul, hy, map_zero]
      have hπ0 : ∀ i : Fin n, πHi i y = 0 := fun i ↦ (mem_nonZeroDivisors_iff.mp hnzd).1 _ (h0 i)
      rw [← hπHi_sum y]; simp [hπ0]
    · have h0 : ∀ i : Fin n, x₀ * πHi i y = 0 := fun i ↦ by
        rw [← hπHi_mul, mul_comm, hy, map_zero]
      have hπ0 : ∀ i : Fin n, πHi i y = 0 := fun i ↦ (mem_nonZeroDivisors_iff.mp hnzd).1 _ (h0 i)
      rw [← hπHi_sum y]; simp [hπ0]
  have htf_hi : Module.IsTorsionFree ℤ_[2] (dyadicHiRing F H D.τ) :=
    isTorsionFree_dyadicHiRingOver_O D ℤ_[2]
  have hf_inj : Function.Injective (dyadicHiRingBaseChange (F := F) (H := H) O₀ D.τ) := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    have hex : ∃ i₀ : Fin n, b.coord i₀ 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact (one_ne_zero : (1 : O₀) ≠ 0) (by
        rw [← b.sum_repr 1]
        exact Finset.sum_eq_zero fun i _ ↦ by rw [← b.coord_apply, h i, zero_smul])
    obtain ⟨i₀, hi₀⟩ := hex
    have hπ1 : πHi i₀ (dyadicHiRingBaseChange O₀ D.τ r) = (b.coord i₀ 1) • r := by
      have hmul := hπHi_mul i₀ r 1
      rw [mul_one] at hmul
      rw [hmul]
      have hone : πHi i₀ 1 = (b.coord i₀ 1) • (1 : dyadicHiRing F H D.τ) := by
        change Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (πM i₀ 1)) = _
        have hπM1 : πM i₀ 1 = (b.coord i₀ 1) • (1 : MonoidAlgebra ℤ_[2] G) := by
          rw [MonoidAlgebra.one_def, hπM_single, MonoidAlgebra.one_def, MonoidAlgebra.smul_single,
            smul_eq_mul, mul_one]
        rw [hπM1, ← Ideal.Quotient.mkₐ_eq_mk ℤ_[2], ← Ideal.Quotient.mkₐ_eq_mk ℤ_[2],
          map_smul, map_smul, map_one (Ideal.Quotient.mkₐ ℤ_[2] _),
          map_one (Ideal.Quotient.mkₐ ℤ_[2] _)]
      rw [hone, mul_smul_comm, mul_one]
    rw [hr, map_zero] at hπ1
    exact htf_hi.isSMulRegular (IsRegular.of_ne_zero hi₀) (hπ1.symm.trans (smul_zero _).symm)
  let f : dyadicHiRing F H D.τ →+* dyadicHiRingOver F H O₀ D.τ :=
    (dyadicHiRingBaseChange (F := F) (H := H) O₀ D.τ).toRingHom
  let : Algebra (dyadicHiRing F H D.τ) (dyadicHiRingOver F H O₀ D.τ) := f.toAlgebra
  have : IsScalarTower ℤ_[2] (dyadicHiRing F H D.τ) (dyadicHiRingOver F H O₀ D.τ) :=
    IsScalarTower.of_algebraMap_eq' (dyadicHiRingBaseChange O₀ D.τ).comp_algebraMap.symm
  have : Module.Finite ℤ_[2] (dyadicHiRingOver F H O₀ D.τ) :=
    moduleFinite_dyadicHiRingOver_padicInt O₀ D.τ
  have : Module.Finite (dyadicHiRing F H D.τ) (dyadicHiRingOver F H O₀ D.τ) :=
    Module.Finite.of_restrictScalars_finite ℤ_[2] _ _
  have : Algebra.IsIntegral (dyadicHiRing F H D.τ) (dyadicHiRingOver F H O₀ D.τ) :=
    Algebra.IsIntegral.of_finite _ _
  have hf_int : f.IsIntegral := Algebra.IsIntegral.isIntegral
  have hspan : Ideal.span {f x₀} = Ideal.map f (Ideal.span {x₀}) := by simp [Ideal.map_span]
  have htop : Ideal.span {f x₀} ≠ ⊤ := fun h ↦ by
    rw [hspan] at h
    exact hnu (Ideal.span_singleton_eq_top.mp ((Ideal.map_eq_top_iff f hf_inj hf_int).mp h))
  exact ⟨hy_nzd, fun hu ↦ htop (Ideal.span_singleton_eq_top.mpr hu)⟩

end DyadicRingProps

end Lib.BrumerStark
