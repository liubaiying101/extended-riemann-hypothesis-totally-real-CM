module

public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.TypeStar
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.DiscreteValuationRing.IntegralClosure.Basic
import TauCeti.RingTheory.Henselian.Basic

/-!
# Finite `ℤ_ℓ`-DVRs, Splitting DVRs, and Rank-`d` Cardinalities

Provides the `p`-adic DVR infrastructure used throughout Dasgupta–Kakde §§4–5:

* `splittingDVR ℓ n`: the integral closure of `ℤ_[ℓ]` in the splitting field of `X^n - 1` over
  `ℚ_[ℓ]`, a finite free `ℤ_[ℓ]`-DVR with `HasEnoughRootsOfUnity (splittingDVR ℓ n) n`.
* Structural facts for any finite `ℤ_[ℓ]`-DVR `O`: `FaithfulSMul ℤ_[ℓ] O`, `CharZero O`,
  `Module.Flat ℤ O`, `Module.Free ℤ_[ℓ] O`, `Module.FaithfullyFlat ℤ_[ℓ] O`,
  `ExpChar (IsLocalRing.ResidueField O) ℓ`, finiteness of `O ⧸ (m)`, unit criterion
  `isUnit_one_sub_of_coprime_order` for `1 - ζ` (`ord(ζ)` coprime to `ℓ`, `ζ ≠ 1`), and
  rank-`d` cardinality formulas `card_quotient_span_algebraMap_padicInt` and `card_tensor_padicInt`.
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped TensorProduct nonZeroDivisors

namespace Lib.BrumerStark.ClassNumber

/-! ### Splitting DVR `splittingDVR ℓ n` -/

section SplittingDVR

/-- The splitting field of `X^n - 1` over `ℚ_[ℓ]`. -/
abbrev splittingFieldPadic (ℓ n : ℕ) [Fact ℓ.Prime] : Type :=
  (Polynomial.X ^ n - 1 : Polynomial ℚ_[ℓ]).SplittingField

/-- The integral closure of `ℤ_[ℓ]` in the splitting field of `X^n - 1` over `ℚ_[ℓ]`. -/
def splittingDVR (ℓ n : ℕ) [Fact ℓ.Prime] : Type :=
  integralClosure ℤ_[ℓ] (splittingFieldPadic ℓ n)

instance instCommRingSplittingDVR (ℓ n : ℕ) [Fact ℓ.Prime] :
    CommRing (splittingDVR ℓ n) :=
  inferInstanceAs (CommRing (integralClosure ℤ_[ℓ] (splittingFieldPadic ℓ n)))

instance instIsDomainSplittingDVR (ℓ n : ℕ) [Fact ℓ.Prime] :
    IsDomain (splittingDVR ℓ n) :=
  inferInstanceAs (IsDomain (integralClosure ℤ_[ℓ] (splittingFieldPadic ℓ n)))

instance instAlgebraPadicIntSplittingDVR (ℓ n : ℕ) [Fact ℓ.Prime] :
    Algebra ℤ_[ℓ] (splittingDVR ℓ n) :=
  inferInstanceAs (Algebra ℤ_[ℓ] (integralClosure ℤ_[ℓ] (splittingFieldPadic ℓ n)))

instance instIsDiscreteValuationRingSplittingDVR (ℓ n : ℕ) [Fact ℓ.Prime] :
    IsDiscreteValuationRing (splittingDVR ℓ n) :=
  TauCeti.integralClosure.isDiscreteValuationRing ℤ_[ℓ] ℚ_[ℓ] (splittingFieldPadic ℓ n)

instance instModuleFiniteSplittingDVR (ℓ n : ℕ) [Fact ℓ.Prime] :
    Module.Finite ℤ_[ℓ] (splittingDVR ℓ n) :=
  TauCeti.IsIntegralClosure.finite_of_isAdicComplete ℤ_[ℓ] ℚ_[ℓ] (splittingFieldPadic ℓ n)
    (integralClosure ℤ_[ℓ] (splittingFieldPadic ℓ n))

/-- `splittingDVR ℓ n` has enough `n`-th roots of unity whenever `n ≠ 0`. -/
theorem hasEnoughRootsOfUnity_splittingDVR (ℓ n : ℕ) [Fact ℓ.Prime] (hn : n ≠ 0) :
    HasEnoughRootsOfUnity (splittingDVR ℓ n) n := by
  classical
  have : NeZero n := ⟨hn⟩
  let K := splittingFieldPadic ℓ n
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[ℓ] K).injective
  have hne : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hsplit : ((X ^ n - 1 : ℚ_[ℓ][X]).map (algebraMap ℚ_[ℓ] K)).Splits :=
    SplittingField.splits (X ^ n - 1 : ℚ_[ℓ][X])
  have hmap : (X ^ n - 1 : ℚ_[ℓ][X]).map (algebraMap ℚ_[ℓ] K) = (X ^ n - 1 : K[X]) := by
    simp
  rw [hmap] at hsplit
  have hcard : (X ^ n - 1 : K[X]).roots.card = n := by
    rw [splits_iff_card_roots.mp hsplit]
    simpa using natDegree_X_pow_sub_C (R := K) (n := n) (a := 1)
  have hsep : (X ^ n - 1 : K[X]).Separable :=
    separable_X_pow_sub_C 1 hne one_ne_zero
  have hnodup : (nthRoots n (1 : K)).Nodup := by
    simpa [nthRoots] using nodup_roots hsep
  have hcard_roots : Nat.card (rootsOfUnity n K) = n := by
    rw [Nat.card_congr (rootsOfUnityEquivNthRoots K n), Nat.card_eq_fintype_card,
      Fintype.card_of_subtype (nthRoots n (1 : K)).toFinset (fun _ ↦ Multiset.mem_toFinset),
      Multiset.toFinset_card_of_nodup hnodup]
    simpa [nthRoots] using hcard
  obtain ⟨ζ, hζ⟩ := card_rootsOfUnity_eq_iff_exists_isPrimitiveRoot.mp hcard_roots
  have hζ_int : IsIntegral ℤ_[ℓ] ζ :=
    ⟨X ^ n - 1, monic_X_pow_sub_C 1 hn, by simp [hζ.pow_eq_one]⟩
  exact ⟨⟨⟨ζ, hζ_int⟩, ⟨Subtype.ext hζ.pow_eq_one, fun l hl ↦
    hζ.dvd_of_pow_eq_one l (congrArg Subtype.val hl)⟩⟩, rootsOfUnity.isCyclic _ _⟩

end SplittingDVR

/-! ### General properties of finite `ℤ_[ℓ]`-DVRs -/

section PadicDVRProps

variable {ℓ : ℕ} [Fact ℓ.Prime]
  (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O]

/-- Any finite `ℤ_[ℓ]`-DVR is faithful over `ℤ_[ℓ]`. -/
theorem faithfulSMul_of_isDVR_padicInt : FaithfulSMul ℤ_[ℓ] O := by
  refine (faithfulSMul_iff_algebraMap_injective ℤ_[ℓ] O).mpr
    ((RingHom.injective_iff_ker_eq_bot _).mpr ?_)
  by_contra hne
  have hprime : (RingHom.ker (algebraMap ℤ_[ℓ] O)).IsPrime := RingHom.ker_isPrime _
  have hmax : (RingHom.ker (algebraMap ℤ_[ℓ] O)).IsMaximal :=
    Ideal.IsPrime.isMaximal hprime hne
  let : Field (ℤ_[ℓ] ⧸ RingHom.ker (algebraMap ℤ_[ℓ] O)) := Ideal.Quotient.field _
  let : Algebra (ℤ_[ℓ] ⧸ RingHom.ker (algebraMap ℤ_[ℓ] O)) O :=
    RingHom.toAlgebra (RingHom.kerLift (algebraMap ℤ_[ℓ] O))
  have : IsScalarTower ℤ_[ℓ] (ℤ_[ℓ] ⧸ RingHom.ker (algebraMap ℤ_[ℓ] O)) O :=
    .of_algebraMap_eq fun _ ↦ rfl
  have : Module.Finite (ℤ_[ℓ] ⧸ RingHom.ker (algebraMap ℤ_[ℓ] O)) O :=
    Module.Finite.of_restrictScalars_finite ℤ_[ℓ] _ O
  have : Algebra.IsIntegral (ℤ_[ℓ] ⧸ RingHom.ker (algebraMap ℤ_[ℓ] O)) O :=
    Algebra.IsIntegral.of_finite _ _
  exact IsDiscreteValuationRing.not_isField O
    (isField_of_isIntegral_of_isField'
      (Field.toIsField (ℤ_[ℓ] ⧸ RingHom.ker (algebraMap ℤ_[ℓ] O))))

/-- Any finite `ℤ_[ℓ]`-DVR has characteristic zero. -/
theorem charZero_of_isDVR_padicInt (ℓ : ℕ) [Fact ℓ.Prime]
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O] : CharZero O := by
  have := faithfulSMul_of_isDVR_padicInt (ℓ := ℓ) O
  exact charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective ℤ_[ℓ] O)

/-- Any finite `ℤ_[ℓ]`-DVR is flat over `ℤ`. -/
theorem moduleFlat_int_of_isDVR_padicInt (ℓ : ℕ) [Fact ℓ.Prime]
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O] : Module.Flat ℤ O := by
  have := charZero_of_isDVR_padicInt ℓ O
  exact Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.mpr <| by
    rw [eq_bot_iff]
    rintro x ⟨⟨n, hn⟩, hnx⟩
    change n • x = 0 at hnx
    rw [zsmul_eq_mul, mul_eq_zero, Int.cast_eq_zero] at hnx
    exact hnx.resolve_left (nonZeroDivisors.ne_zero hn)

/-- Any finite `ℤ_[ℓ]`-DVR is a free `ℤ_[ℓ]`-module. -/
theorem moduleFree_padicInt_of_isDVR : Module.Free ℤ_[ℓ] O := by
  have := faithfulSMul_of_isDVR_padicInt (ℓ := ℓ) O
  have : Module.IsTorsionFree ℤ_[ℓ] O := .of_smul_eq_zero fun r x hr ↦ by
    rw [Algebra.smul_def, mul_eq_zero] at hr
    exact hr.imp_left fun h ↦
      FaithfulSMul.algebraMap_injective ℤ_[ℓ] O (h.trans (map_zero _).symm)
  exact Module.free_of_finite_type_torsion_free'

/-- Any finite `ℤ_[ℓ]`-DVR is faithfully flat over `ℤ_[ℓ]`. -/
theorem faithfullyFlat_padicInt_of_isDVR : Module.FaithfullyFlat ℤ_[ℓ] O := by
  have := moduleFree_padicInt_of_isDVR (ℓ := ℓ) O
  infer_instance

/-- The residue field of any finite `ℤ_[ℓ]`-DVR has exponential characteristic `ℓ`. -/
theorem expChar_residueField_of_isDVR_padicInt :
    ExpChar (IsLocalRing.ResidueField O) ℓ := by
  have := faithfulSMul_of_isDVR_padicInt (ℓ := ℓ) O
  have : Algebra.IsIntegral ℤ_[ℓ] O := Algebra.IsIntegral.of_finite ℤ_[ℓ] O
  have : IsLocalHom (algebraMap ℤ_[ℓ] O) := Algebra.IsIntegral.isLocalHom ℤ_[ℓ] O
  have hnu : ¬IsUnit (ℓ : O) := fun hu ↦
    PadicInt.not_isUnit_iff_dvd.mpr dvd_rfl
      (isUnit_of_map_unit (algebraMap ℤ_[ℓ] O) (ℓ : ℤ_[ℓ]) (by simpa using hu))
  have hres : ((ℓ : ℕ) : IsLocalRing.ResidueField O) = 0 := by
    rw [← map_natCast (IsLocalRing.residue O)]
    exact not_not.mp ((IsLocalRing.residue_ne_zero_iff_isUnit (x := (ℓ : O))).not.mpr hnu)
  have hchar : CharP (IsLocalRing.ResidueField O) ℓ := ringChar.of_eq <|
    ((Nat.dvd_prime Fact.out).mp (ringChar.dvd hres)).resolve_left CharP.ringChar_ne_one
  exact ExpChar.prime Fact.out

/-- If `ζ ∈ Oˣ` has order dividing `m` with `Nat.Coprime m ℓ` and `ζ ≠ 1`, then `1 - ζ` is a unit
in `O`. -/
theorem isUnit_one_sub_of_coprime_order {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O]
    {ζ : Oˣ} {m : ℕ} (hpow : ζ ^ m = 1) (hcop : Nat.Coprime m ℓ) (hne : ζ ≠ 1) :
    IsUnit ((1 : O) - (ζ : O)) := by
  by_contra hnu
  have hres0 : IsLocalRing.residue O ((1 : O) - (ζ : O)) = 0 :=
    not_not.mp ((IsLocalRing.residue_ne_zero_iff_isUnit (x := (1 : O) - (ζ : O))).not.mpr hnu)
  have hres1 : IsLocalRing.residue O (ζ : O) = 1 := by
    rw [map_sub, map_one, sub_eq_zero] at hres0
    exact hres0.symm
  have hmul : ((1 : O) - (ζ : O)) * ∑ i ∈ Finset.range m, (ζ : O) ^ i = 0 := by
    rw [mul_comm, geom_sum_mul_neg]
    simp [← Units.val_pow_eq_pow_val, hpow]
  have hne0 : (1 : O) - (ζ : O) ≠ 0 :=
    sub_ne_zero.mpr (mt (fun h ↦ Units.ext h.symm) hne)
  have hsum : ∑ i ∈ Finset.range m, (ζ : O) ^ i = 0 :=
    (mul_eq_zero.mp hmul).resolve_left hne0
  have hm0 : ((m : ℕ) : IsLocalRing.ResidueField O) = 0 := by
    have := congrArg (IsLocalRing.residue O) hsum
    simpa [map_sum, map_pow, hres1] using this
  have := expChar_residueField_of_isDVR_padicInt (ℓ := ℓ) O
  have : CharP (IsLocalRing.ResidueField O) ℓ := (expChar_prime_iff _ Fact.out).mp inferInstance
  have hdvd : ℓ ∣ m := (CharP.cast_eq_zero_iff _ ℓ m).mp hm0
  have hdvd1 : ℓ ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd dvd_rfl
  exact (Fact.out : ℓ.Prime).not_dvd_one hdvd1

/-- Rank-`d` quotient cardinality formula:
`#(O ⧸ algebraMap b) = (#(ℤ_[ℓ] ⧸ (b))) ^ finrank ℤ_[ℓ] O`. -/
theorem card_quotient_span_algebraMap_padicInt (b : ℤ_[ℓ]) :
    Nat.card (O ⧸ Ideal.span {algebraMap ℤ_[ℓ] O b}) =
      (Nat.card (ℤ_[ℓ] ⧸ Ideal.span {b})) ^ Module.finrank ℤ_[ℓ] O := by
  have hmap : (Ideal.span {b}).map (algebraMap ℤ_[ℓ] O) = Ideal.span {algebraMap ℤ_[ℓ] O b} := by
    rw [Ideal.map_span, Set.image_singleton]
  have := moduleFree_padicInt_of_isDVR (ℓ := ℓ) O
  let basis := Module.finBasis ℤ_[ℓ] O
  let e := (Ideal.quotEquivOfEq hmap.symm).toEquiv.trans
    ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot O (Ideal.span {b})).toEquiv.trans
      ((basis.equivFun.rTensor (ℤ_[ℓ] ⧸ Ideal.span {b})) ≪≫ₗ
        (TensorProduct.comm ℤ_[ℓ] _ (ℤ_[ℓ] ⧸ Ideal.span {b})) ≪≫ₗ
        (TensorProduct.piScalarRight ℤ_[ℓ] ℤ_[ℓ] (ℤ_[ℓ] ⧸ Ideal.span {b})
          (Fin (Module.finrank ℤ_[ℓ] O)))).toEquiv)
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_fin]

/-- Rank-`d` base-change cardinality formula:
`#(O ⊗[ℤ_[ℓ]] M) = (#M) ^ finrank ℤ_[ℓ] O`. -/
theorem card_tensor_padicInt (M : Type*) [AddCommGroup M] [Module ℤ_[ℓ] M] :
    Nat.card (O ⊗[ℤ_[ℓ]] M) = (Nat.card M) ^ Module.finrank ℤ_[ℓ] O := by
  have := moduleFree_padicInt_of_isDVR (ℓ := ℓ) O
  let b := Module.finBasis ℤ_[ℓ] O
  let e : O ⊗[ℤ_[ℓ]] M ≃ₗ[ℤ_[ℓ]] (Fin (Module.finrank ℤ_[ℓ] O) → M) :=
    (b.equivFun.rTensor M) ≪≫ₗ (TensorProduct.comm ℤ_[ℓ] _ M) ≪≫ₗ
      (TensorProduct.piScalarRight ℤ_[ℓ] ℤ_[ℓ] M (Fin (Module.finrank ℤ_[ℓ] O)))
  rw [Nat.card_congr e.toEquiv, Nat.card_fun, Nat.card_fin]

/-- For any nonzero `b : ℤ_[ℓ]`, `#(ℤ_[ℓ] ⧸ (b)) = ‖(b : ℚ_[ℓ])‖⁻¹`. -/
theorem card_quotient_span_padicInt_eq_inv_norm {b : ℤ_[ℓ]} (hb : b ≠ 0) :
    (Nat.card (ℤ_[ℓ] ⧸ Ideal.span {b}) : ℝ) = ‖(b : ℚ_[ℓ])‖⁻¹ := by
  have hspan : Ideal.span {b} = Ideal.span {(ℓ : ℤ_[ℓ]) ^ b.valuation} :=
    (Ideal.span_singleton_eq_span_singleton.mpr
      ⟨PadicInt.unitCoeff hb, by simpa [mul_comm] using (PadicInt.unitCoeff_spec hb).symm⟩).symm
  let e : (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ]) ^ b.valuation}) ≃+* ZMod (ℓ ^ b.valuation) :=
    (Ideal.quotEquivOfEq (PadicInt.ker_toZModPow b.valuation).symm).trans
      (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective _))
  have : NeZero (ℓ ^ b.valuation) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  rw [hspan, Nat.card_congr e.toEquiv, Nat.card_zmod, Nat.cast_pow,
    PadicInt.norm_coe, PadicInt.norm_eq_zpow_neg_valuation hb, zpow_neg, inv_inv, zpow_natCast]

/-- For any nonzero natural number `m`, `O ⧸ Ideal.span {(m : O)}` is finite. -/
theorem finite_quotient_span_natCast_of_isDVR_padicInt (ℓ : ℕ) [Fact ℓ.Prime]
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O] {m : ℕ} (hm : m ≠ 0) :
    Finite (O ⧸ Ideal.span {(m : O)}) := by
  have hb : (m : ℤ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hb' : ((m : ℤ_[ℓ]) : ℚ_[ℓ]) ≠ 0 := by
    rw [PadicInt.coe_natCast]; exact Nat.cast_ne_zero.mpr hm
  have h1 := card_quotient_span_padicInt_eq_inv_norm hb
  have h2 : Nat.card (ℤ_[ℓ] ⧸ Ideal.span {(m : ℤ_[ℓ])}) ≠ 0 := fun h ↦ by
    rw [h, Nat.cast_zero] at h1
    exact inv_ne_zero (norm_ne_zero_iff.mpr hb') h1.symm
  have h3 := card_quotient_span_algebraMap_padicInt (ℓ := ℓ) O (m : ℤ_[ℓ])
  rw [map_natCast] at h3
  exact Nat.finite_of_card_ne_zero (h3 ▸ pow_ne_zero _ h2)

end PadicDVRProps

end Lib.BrumerStark.ClassNumber
