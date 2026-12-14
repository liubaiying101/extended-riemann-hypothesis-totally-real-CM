module

public import Lib.BrumerStark.ClassNumber.ChiComponent
public import Lib.BrumerStark.ClassNumber.FaithfulReduction
public import Lib.BrumerStark.Core.Basic
public import Lib.BrumerStark.Selmer.Basic
public import Lib.BrumerStark.Selmer.Finite
public import Lib.BrumerStark.Statement.OddTarget
import Lib.BrumerStark.ClassNumber.PadicDVR
import Lib.BrumerStark.Core.FittingBridge
import Lib.BrumerStark.Core.IndexProduct
import Lib.BrumerStark.Ribet.RingBridge
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.PiTensorProduct
import TauCeti.RingTheory.FittingIdeal.BaseChange
import TauCeti.RingTheory.FittingIdeal.Basic

/-!
# Dasgupta–Kakde §4 Reassembly and `InclusionImpliesEqualityProp`

Assembles `FaithfulReduction.chiComponent_fittingIdeal_eq_of_odd` over all odd characters `χ` of
the prime-to-`ℓ` subgroup `G' = primeToEllSubgroup ℓ Gal(H/F)` into `O[G]⁻` via
`minusGroupRingEquivPiChi` (Dasgupta–Kakde (2023), eqs. (49), (55)–(56)), and descends from
`O = splittingDVR ℓ (Monoid.exponent G)` to `ℤ_[ℓ]` by faithful flatness, proving
`inclusionImpliesEquality : InclusionImpliesEqualityProp`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative

namespace Lib.BrumerStark.ClassNumber

section Reassembly

variable {ℓ : ℕ} [Fact ℓ.Prime]
  (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]

private theorem isUnit_natCast_padicInt_of_coprime {n : ℕ} (hcop : Nat.Coprime n ℓ) :
    IsUnit (n : ℤ_[ℓ]) := by
  by_contra hnu
  have hdvd : (ℓ : ℤ_[ℓ]) ∣ (n : ℤ_[ℓ]) :=
    (PadicInt.norm_lt_one_iff_dvd (n : ℤ_[ℓ])).mp (PadicInt.not_isUnit_iff.mp hnu)
  obtain ⟨a, ha⟩ := hdvd
  have hval := congrArg PadicInt.toZMod ha
  have hℓ0 : (PadicInt.toZMod (ℓ : ℤ_[ℓ]) : ZMod ℓ) = 0 := by
    rw [map_natCast, ZMod.natCast_self]
  rw [map_natCast, map_mul, hℓ0, zero_mul] at hval
  have hℓn : ℓ ∣ n := (ZMod.natCast_eq_zero_iff n ℓ).mp hval
  exact (Fact.out : ℓ.Prime).not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hℓn dvd_rfl)

/-- **DK §4 reassembly over `O[G]⁻`** (eqs. (49), (55)–(56)): assuming `FittingInclusionProp`, for any finite `ℤ_[ℓ]`-DVR `O` with enough
`exponent G`-th roots of unity, `Fitt_{O[G]⁻}(O[G]⁻ ⊗ Sel_{Sram}^T(H)) = (Θ_{Sram,T}^#)`. -/
theorem minusGroupRing_fittingIdeal_eq
    {C : BaseFieldClass} (hfit : FittingInclusionFor C) (hC : C.pred F)
    (D : DKSData ℓ F H) (Sram : Finset (HeightOneSpectrum (𝓞 F)))
    (hSram : IsRamifiedPrimeSet F H Sram)
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O]
    [HasEnoughRootsOfUnity O (Monoid.exponent (H ≃ₐ[F] H))]
    (Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H))
    (hΘ : IsStickelbergerSharpT F H Sram D.T Θ_sharp) :
    let R_O := minusGroupRing O (H ≃ₐ[F] H) (cmConjAut F H)
    TauCeti.fittingIdeal R_O (R_O ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] SelmerModule F H Sram D.T) 0 =
      Ideal.span {algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) R_O Θ_sharp} := by
  let G := H ≃ₐ[F] H
  let c := cmConjAut F H
  let R_O := minusGroupRing O G c
  let G' := primeToEllSubgroup ℓ G
  have hG'_cop := coprime_card_primeToEllSubgroup ℓ G
  have hG'_idx := exists_index_primeToEllSubgroup ℓ G
  have hcG' : c ∈ G' := Ribet.cmConjAut_mem_G' D.hℓ_odd hG'_idx
  have h2O : IsUnit (2 : O) := Ribet.isUnit_two_of_padicIntAlgebra D.hℓ_odd O
  have hG'_unit : IsUnit (Nat.card G' : O) := by
    simpa only [map_natCast] using
      (isUnit_natCast_padicInt_of_coprime hG'_cop).map (algebraMap ℤ_[ℓ] O)
  let e := minusGroupRingEquivPiChi (O := O) (cmConjAut_mul_self F H) (cmConjAut_ne_one F H)
    h2O hcG' hG'_unit
  have hcomp : ∀ χ : oddSubgroupChars O G G' c,
      Ideal.map (minusGroupRingToChi hcG' χ.1 χ.2).toRingHom
        (TauCeti.fittingIdeal R_O (R_O ⊗[MonoidAlgebra ℤ G] SelmerModule F H Sram D.T) 0) =
      Ideal.map (minusGroupRingToChi hcG' χ.1 χ.2).toRingHom
        (Ideal.span {algebraMap (MonoidAlgebra ℤ G) R_O Θ_sharp}) := fun χ ↦ by
    let _ : Algebra R_O (chiComponent O G G' χ.1) :=
      (minusGroupRingToChi hcG' χ.1 χ.2).toRingHom.toAlgebra
    have hst : IsScalarTower (MonoidAlgebra ℤ G) R_O (chiComponent O G G' χ.1) :=
      IsScalarTower.of_algebraMap_eq fun z ↦ by
        induction z using MonoidAlgebra.induction_linear with
        | zero => simp
        | add a b ha hb => simp only [map_add, ha, hb]
        | single g n =>
          simp only [IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ G) (MonoidAlgebra O G) R_O,
            IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ G) (MonoidAlgebra O G)
              (chiComponent O G G' χ.1),
            MonoidAlgebra.algebraMap_def, MonoidAlgebra.mapRingHom_single,
            Ideal.Quotient.algebraMap_eq]
          rfl
    have h1 := TauCeti.fittingIdeal_baseChange (R := R_O) (S := chiComponent O G G' χ.1)
      (M := R_O ⊗[MonoidAlgebra ℤ G] SelmerModule F H Sram D.T) 0
    have hcongr := TauCeti.fittingIdeal_congr
      (TensorProduct.AlgebraTensorModule.cancelBaseChange (MonoidAlgebra ℤ G) R_O
        (chiComponent O G G' χ.1) (chiComponent O G G' χ.1) (SelmerModule F H Sram D.T)) 0
    have hchi := chiComponent_fittingIdeal_eq_of_odd F H hfit hC D Sram hSram O G'
      hG'_cop hG'_idx χ.1 χ.2 Θ_sharp hΘ
    rw [Ideal.map_span, Set.image_singleton]
    change Ideal.map (algebraMap R_O (chiComponent O G G' χ.1))
        (TauCeti.fittingIdeal R_O (R_O ⊗[MonoidAlgebra ℤ G] SelmerModule F H Sram D.T) 0) =
      Ideal.span {(algebraMap R_O (chiComponent O G G' χ.1)
        (algebraMap (MonoidAlgebra ℤ G) R_O Θ_sharp))}
    rw [← hst.algebraMap_apply]
    exact h1.symm.trans (hcongr.trans hchi)
  have heq_map : Ideal.map e.toRingHom
      (TauCeti.fittingIdeal R_O (R_O ⊗[MonoidAlgebra ℤ G] SelmerModule F H Sram D.T) 0) =
      Ideal.map e.toRingHom (Ideal.span {algebraMap (MonoidAlgebra ℤ G) R_O Θ_sharp}) := by
    have hpi : ∀ (I J : Ideal (∀ χ : oddSubgroupChars O G G' c, chiComponent O G G' χ.1)),
        (∀ χ, Ideal.map (Pi.evalRingHom _ χ) I = Ideal.map (Pi.evalRingHom _ χ) J) → I = J := by
      intro I J hIJ
      classical
      let _ : Fintype (oddSubgroupChars O G G' c) := Fintype.ofFinite _
      have hle : ∀ (A B : Ideal (∀ χ : oddSubgroupChars O G G' c, chiComponent O G G' χ.1)),
          (∀ χ, Ideal.map (Pi.evalRingHom _ χ) A ≤ Ideal.map (Pi.evalRingHom _ χ) B) →
          A ≤ B := fun A B hAB x hx ↦ by
        have hcompB : ∀ χ, Pi.single χ (x χ) ∈ B := fun χ ↦ by
          have hmem : x χ ∈ Ideal.map (Pi.evalRingHom _ χ) B :=
            hAB χ (Ideal.mem_map_of_mem _ hx)
          rw [Ideal.mem_map_iff_of_surjective _ (Function.surjective_eval χ)] at hmem
          obtain ⟨y, hyB, hyx⟩ := hmem
          have hmul : Pi.single χ (1 : chiComponent O G G' χ.1) * y = Pi.single χ (x χ) := by
            ext χ'; by_cases h : χ' = χ
            · subst h; simpa using hyx
            · simp [Pi.single_eq_of_ne h]
          exact hmul ▸ B.mul_mem_left _ hyB
        have hsum : x = ∑ χ : oddSubgroupChars O G G' c, Pi.single χ (x χ) := by
          ext χ; simp [Finset.sum_apply]
        rw [hsum]
        exact B.sum_mem fun χ _ ↦ hcompB χ
      exact le_antisymm (hle I J fun χ ↦ (hIJ χ).le) (hle J I fun χ ↦ (hIJ χ).ge)
    refine hpi _ _ fun χ ↦ ?_
    rw [Ideal.map_map, Ideal.map_map]
    exact hcomp χ
  ext a
  have hiff : ∀ (I : Ideal R_O), a ∈ I ↔ e a ∈ Ideal.map e.toRingHom I := fun I ↦ by
    rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
    exact ⟨fun ha ↦ ⟨a, ha, rfl⟩, fun ⟨b, hb, hba⟩ ↦ e.injective hba ▸ hb⟩
  rw [hiff, heq_map, ← hiff]

private def minusGroupRingBaseChange {A B G : Type} [CommRing A] [CommRing B] [Algebra A B]
    [CommGroup G] (c : G) :
    minusGroupRing A G c →+* minusGroupRing B G c :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (MonoidAlgebra.mapRingHom G (algebraMap A B)))
    fun x hx ↦ by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hx
      simp only [RingHom.comp_apply, map_mul, map_add, MonoidAlgebra.mapRingHom_single, map_one]
      rw [← map_add, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

private def minusGroupRingTensorEquiv {A B G : Type} [CommRing A] [CommRing B] [Algebra A B]
    [CommGroup G] (c : G) :
    letI : Algebra (minusGroupRing A G c) (minusGroupRing B G c) :=
      (minusGroupRingBaseChange c).toAlgebra
    (minusGroupRing A G c ⊗[A] B) ≃ₗ[minusGroupRing A G c] minusGroupRing B G c := by
  letI : Algebra (minusGroupRing A G c) (minusGroupRing B G c) :=
    (minusGroupRingBaseChange c).toAlgebra
  have hst : IsScalarTower A (minusGroupRing A G c) (minusGroupRing B G c) :=
    IsScalarTower.of_algebraMap_eq fun a ↦ by
      change Ideal.Quotient.mk _ (MonoidAlgebra.single 1 (algebraMap A B a)) =
        minusGroupRingBaseChange c (Ideal.Quotient.mk _ (MonoidAlgebra.single 1 a))
      simp [minusGroupRingBaseChange, MonoidAlgebra.mapRingHom_single]
  let fwd : (minusGroupRing A G c ⊗[A] B) →ₗ[minusGroupRing A G c] minusGroupRing B G c :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun r ↦
          { toFun := fun b ↦
              algebraMap (minusGroupRing A G c) (minusGroupRing B G c) r *
                algebraMap B (minusGroupRing B G c) b
            map_add' := fun _ _ ↦ by rw [map_add, mul_add]
            map_smul' := fun a b ↦ by
              simp only [RingHom.id_apply, Algebra.smul_def, map_mul,
                IsScalarTower.algebraMap_apply A B (minusGroupRing B G c)]
              ring }
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, add_mul]
        map_smul' := fun s r ↦ LinearMap.ext fun b ↦ by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Algebra.smul_def,
            Algebra.algebraMap_self, RingHom.id_apply, map_mul]
          ring }
  have hfwd_tmul : ∀ (r : minusGroupRing A G c) (b : B),
      fwd (r ⊗ₜ[A] b) = algebraMap (minusGroupRing A G c) (minusGroupRing B G c) r *
        algebraMap B (minusGroupRing B G c) b := fun _ _ ↦ by
    change TensorProduct.AlgebraTensorModule.lift _ _ = _
    simp
  let rawInv : MonoidAlgebra B G →+ (minusGroupRing A G c ⊗[A] B) :=
    { toFun := fun x ↦ (MonoidAlgebra.coeffAddEquiv x).sum fun g b ↦
        (Ideal.Quotient.mk _ (MonoidAlgebra.single g (1 : A)) : minusGroupRing A G c) ⊗ₜ[A] b
      map_zero' := by simp
      map_add' := fun x y ↦ by
        rw [map_add]
        exact Finsupp.sum_add_index' (fun _ ↦ TensorProduct.tmul_zero _ _)
          (fun _ _ _ ↦ TensorProduct.tmul_add _ _ _) }
  have hraw_single : ∀ (g : G) (b : B),
      rawInv (MonoidAlgebra.single g b) =
        (Ideal.Quotient.mk _ (MonoidAlgebra.single g (1 : A)) : minusGroupRing A G c) ⊗ₜ[A] b :=
    fun g b ↦ by
      change (Finsupp.single g b).sum _ = _
      exact Finsupp.sum_single_index (TensorProduct.tmul_zero _ _)
  have hraw_mem_ker : ∀ x ∈ Ideal.span
      {MonoidAlgebra.single (1 : G) (1 : B) + MonoidAlgebra.single c 1}, rawInv x = 0 := by
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hx
    clear hx
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => rw [mul_add, map_add, hp, hq, add_zero]
    | single g b =>
      rw [add_mul, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
        one_mul, one_mul, map_add, hraw_single, hraw_single, ← TensorProduct.add_tmul, ← map_add]
      have h0 : (Ideal.Quotient.mk
          (Ideal.span {MonoidAlgebra.single (1 : G) (1 : A) + MonoidAlgebra.single c 1})
          (MonoidAlgebra.single g 1 + MonoidAlgebra.single (c * g) 1)) = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem]
        have heq : MonoidAlgebra.single g (1 : A) + MonoidAlgebra.single (c * g) 1 =
            (MonoidAlgebra.single 1 1 + MonoidAlgebra.single c 1) * MonoidAlgebra.single g 1 := by
          rw [add_mul, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
            one_mul, one_mul]
        rw [heq]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      rw [h0, TensorProduct.zero_tmul]
  let invAdd : minusGroupRing B G c →+ (minusGroupRing A G c ⊗[A] B) :=
    QuotientAddGroup.lift _ rawInv hraw_mem_ker
  refine LinearEquiv.ofBijective fwd ⟨?_, ?_⟩
  · refine Function.HasLeftInverse.injective ⟨invAdd, fun t ↦ ?_⟩
    induction t using TensorProduct.inductionOn with
    | tmul r b =>
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
      induction x using MonoidAlgebra.induction_linear with
      | zero => simp
      | add p q hp hq => rw [map_add, TensorProduct.add_tmul, map_add, map_add, hp, hq]
      | single g a =>
        rw [hfwd_tmul]
        have hbase : algebraMap (minusGroupRing A G c) (minusGroupRing B G c)
            (Ideal.Quotient.mk _ (MonoidAlgebra.single g a)) =
            Ideal.Quotient.mk _ (MonoidAlgebra.single g (algebraMap A B a)) := by
          change minusGroupRingBaseChange c (Ideal.Quotient.mk _ (MonoidAlgebra.single g a)) = _
          simp [minusGroupRingBaseChange, MonoidAlgebra.mapRingHom_single]
        rw [hbase]
        change invAdd (Ideal.Quotient.mk _ (MonoidAlgebra.single g (algebraMap A B a)) *
            Ideal.Quotient.mk _ (MonoidAlgebra.single 1 b)) = _
        rw [← map_mul, MonoidAlgebra.single_mul_single, mul_one]
        change rawInv (MonoidAlgebra.single g (algebraMap A B a * b)) = _
        rw [hraw_single, ← Algebra.smul_def, ← TensorProduct.smul_tmul, Algebra.smul_def]
        congr 1
        change Ideal.Quotient.mk _ (MonoidAlgebra.single 1 a * MonoidAlgebra.single g (1 : A)) = _
        rw [MonoidAlgebra.single_mul_single, one_mul, mul_one]
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  · refine Function.HasRightInverse.surjective ⟨invAdd, fun y ↦ ?_⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | single g b =>
      change fwd (rawInv (MonoidAlgebra.single g b)) = _
      rw [hraw_single, hfwd_tmul]
      change minusGroupRingBaseChange c (Ideal.Quotient.mk _ (MonoidAlgebra.single g (1 : A))) *
          Ideal.Quotient.mk _ (MonoidAlgebra.single 1 b) = _
      simp only [minusGroupRingBaseChange, Ideal.Quotient.lift_mk, RingHom.comp_apply,
        MonoidAlgebra.mapRingHom_single, map_one]
      rw [← map_mul, MonoidAlgebra.single_mul_single, mul_one, one_mul]

end Reassembly

/-- **Main `T-CNF-b` Theorem (`InclusionImpliesEqualityFor`):**
Dasgupta–Kakde Theorem 5.1 + §4 reductions imply DK Theorem 3.3 at every odd prime `ℓ`, for any
extension-closed base-field class `C`. -/
theorem inclusionImpliesEqualityFor (C : BaseFieldClass) : InclusionImpliesEqualityFor C := by
  intro hfit ℓ _ F H _ _ _ _ _ _ _ _ hC D Sram hSram Θ_sharp hΘ x
  let G := H ≃ₐ[F] H
  let c := cmConjAut F H
  let R := ellMinusGroupRing F H ℓ
  let O := splittingDVR ℓ (Monoid.exponent G)
  have _ : HasEnoughRootsOfUnity O (Monoid.exponent G) :=
    hasEnoughRootsOfUnity_splittingDVR ℓ (Monoid.exponent G) Monoid.exponent_ne_zero_of_finite
  have _ : Module.Free ℤ_[ℓ] O := moduleFree_padicInt_of_isDVR (ℓ := ℓ) O
  have _ : Module.FaithfullyFlat ℤ_[ℓ] O := faithfullyFlat_padicInt_of_isDVR (ℓ := ℓ) O
  let R_O := minusGroupRing O G c
  let _ : Algebra R R_O := (minusGroupRingBaseChange c).toAlgebra
  have hst : IsScalarTower (MonoidAlgebra ℤ G) R R_O :=
    IsScalarTower.of_algebraMap_eq fun z ↦ by
      induction z using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | single g n =>
        simp only [IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ G) (MonoidAlgebra ℤ_[ℓ] G) R,
          IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ G) (MonoidAlgebra O G) R_O,
          MonoidAlgebra.algebraMap_def, MonoidAlgebra.mapRingHom_single]
        change Ideal.Quotient.mk _ (MonoidAlgebra.single g (n : O)) =
          minusGroupRingBaseChange c (Ideal.Quotient.mk _ (MonoidAlgebra.single g (n : ℤ_[ℓ])))
        simp [minusGroupRingBaseChange, MonoidAlgebra.mapRingHom_single]
  have hff : Module.FaithfullyFlat R R_O :=
    Module.FaithfullyFlat.of_linearEquiv R (R ⊗[ℤ_[ℓ]] O)
      (minusGroupRingTensorEquiv (A := ℤ_[ℓ]) (B := O) c).symm
  have hRO := minusGroupRing_fittingIdeal_eq F H hfit hC D Sram hSram O Θ_sharp hΘ
  have hmap : Ideal.map (algebraMap R R_O)
      (TauCeti.fittingIdeal R (R ⊗[MonoidAlgebra ℤ G] SelmerModule F H Sram D.T) 0) =
      Ideal.map (algebraMap R R_O) (Ideal.span {algebraMap (MonoidAlgebra ℤ G) R Θ_sharp}) := by
    rw [← TauCeti.fittingIdeal_baseChange,
      TauCeti.fittingIdeal_congr (TensorProduct.AlgebraTensorModule.cancelBaseChange
        (MonoidAlgebra ℤ G) R R_O R_O (SelmerModule F H Sram D.T)) 0,
      hRO, Ideal.map_span, Set.image_singleton, ← hst.algebraMap_apply]
  have hfitt : TauCeti.fittingIdeal R (R ⊗[MonoidAlgebra ℤ G] SelmerModule F H Sram D.T) 0 =
      Ideal.span {algebraMap (MonoidAlgebra ℤ G) R Θ_sharp} := by
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := R_O)
        (TauCeti.fittingIdeal R (R ⊗[MonoidAlgebra ℤ G] SelmerModule F H Sram D.T) 0),
      hmap, Ideal.comap_map_eq_self_of_faithfullyFlat (B := R_O)]
  intro y
  rw [memFittingIdealZero_iff, hfitt]

/-- **Main `T-CNF-b` Theorem (`InclusionImpliesEqualityProp`):**
Dasgupta–Kakde Theorem 5.1 + §4 reductions imply DK Theorem 3.3 at every odd prime `ℓ`. -/
theorem inclusionImpliesEquality : InclusionImpliesEqualityProp :=
  inclusionImpliesEqualityFor_all_iff.mp (inclusionImpliesEqualityFor .all)

end Lib.BrumerStark.ClassNumber
