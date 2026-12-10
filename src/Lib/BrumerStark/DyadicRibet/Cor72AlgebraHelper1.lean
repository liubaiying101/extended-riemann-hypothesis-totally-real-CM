module

public import Lib.BrumerStark.Statement.DyadicTarget
import Mathlib.RingTheory.ZMod.LocalRing
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Helper part 1 for `Cor72Algebra`
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative

namespace Lib.BrumerStark.DyadicRibet

namespace Cor72AlgebraHelper

section HighRingInvolution

variable (F H O : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H] [CommRing O]

omit [NumberField F] [IsTotallyReal F] [NumberField H] [IsCMField H] in
lemma algebraMap_minusGroupRing_single {O : Type*} [CommRing O]
    {G : Type*} [CommGroup G] (c : G) (g : G) :
    algebraMap (MonoidAlgebra ℤ G) (minusGroupRing O G c) (MonoidAlgebra.single g (1 : ℤ)) =
      Ideal.Quotient.mk _ (MonoidAlgebra.single g (1 : O)) := by
  change Ideal.Quotient.mk _
    (MonoidAlgebra.mapRingHom G (algebraMap ℤ O) (MonoidAlgebra.single g (1 : ℤ))) = _
  rw [MonoidAlgebra.mapRingHom_single, map_one]

omit [NumberField F] [IsTotallyReal F] [NumberField H] [IsCMField H] in
lemma minusGroupRingInvolution_algebraMap_single {O : Type*} [CommRing O]
    {G : Type*} [CommGroup G] (c : G) (hc : c * c = 1) (g : G) :
    minusGroupRingInvolution O G c hc
      (algebraMap (MonoidAlgebra ℤ G) (minusGroupRing O G c) (MonoidAlgebra.single g (1 : ℤ))) =
      algebraMap (MonoidAlgebra ℤ G) (minusGroupRing O G c) (MonoidAlgebra.single g⁻¹ (1 : ℤ)) := by
  rw [algebraMap_minusGroupRing_single]
  change Ideal.Quotient.mk _ (groupRingInvolution O G (MonoidAlgebra.single g (1 : O))) = _
  rw [groupRingInvolution_single, algebraMap_minusGroupRing_single]

/-- `minusGroupRingInvolution` preserves `Ann(τ - 1)` since `τ⁻¹ - 1 = -τ⁻¹ (τ - 1)`. -/
theorem annihilatorIdeal_tau_map_involution (τ : H ≃ₐ[F] H) :
    Ideal.map
      (minusGroupRingInvolution O (H ≃ₐ[F] H) (cmConjAut F H) (cmConjAut_mul_self F H)).toRingHom
      (annihilatorIdeal (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H))
        (minusGroupRing O (H ≃ₐ[F] H) (cmConjAut F H)) (MonoidAlgebra.single τ (1 : ℤ) - 1))) =
    annihilatorIdeal (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H))
      (minusGroupRing O (H ≃ₐ[F] H) (cmConjAut F H)) (MonoidAlgebra.single τ (1 : ℤ) - 1)) := by
  let e := minusGroupRingInvolution O (H ≃ₐ[F] H) (cmConjAut F H) (cmConjAut_mul_self F H)
  let ι := algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H))
    (minusGroupRing O (H ≃ₐ[F] H) (cmConjAut F H))
  let t := ι (MonoidAlgebra.single τ (1 : ℤ) - 1)
  let u := -ι (MonoidAlgebra.single τ⁻¹ (1 : ℤ))
  let v := -ι (MonoidAlgebra.single τ (1 : ℤ))
  have huv : u * v = 1 := by
    simp only [u, v, neg_mul_neg, ← map_mul, MonoidAlgebra.single_mul_single, inv_mul_cancel,
      mul_one, ← MonoidAlgebra.one_def, map_one]
  have het : e t = u * t := by
    change e (ι (MonoidAlgebra.single τ (1 : ℤ) - 1)) = _
    rw [map_sub, map_sub, map_one, map_one, minusGroupRingInvolution_algebraMap_single]
    simp only [u, t, map_sub, map_one, neg_mul, mul_sub, mul_one, ← map_mul,
      MonoidAlgebra.single_mul_single, inv_mul_cancel, ← MonoidAlgebra.one_def, map_one]
    ring
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    change t * e x = 0
    have hx0 : t * x = 0 := hx
    have he0 : e t * e x = 0 := by rw [← map_mul, hx0, map_zero]
    rw [het] at he0
    calc t * e x = (u * v) * (t * e x) := by rw [huv, one_mul]
      _ = v * ((u * t) * e x) := by ring
      _ = 0 := by rw [he0, mul_zero]
  · intro y hy
    have hy0 : t * y = 0 := hy
    have hxy : t * e.symm y = 0 := by
      rw [← e.map_eq_zero_iff, map_mul, e.apply_symm_apply, het, mul_assoc, hy0, mul_zero]
    exact e.apply_symm_apply y ▸ Ideal.mem_map_of_mem e.toRingHom hxy

/-- The `#`-involution `σ ↦ σ⁻¹` on `dyadicHiRingOver F H O τ` (`BS2` L532). -/
def dyadicHiRingInvolution (τ : H ≃ₐ[F] H) :
    dyadicHiRingOver F H O τ ≃+* dyadicHiRingOver F H O τ :=
  Ideal.quotientEquiv _ _
    (minusGroupRingInvolution O (H ≃ₐ[F] H) (cmConjAut F H) (cmConjAut_mul_self F H))
    (annihilatorIdeal_tau_map_involution F H O τ).symm

/-- Compatibility of `dyadicHiRingInvolution` with `groupRingInvolution` on `ℤ[G]`. -/
theorem dyadicHiRingInvolution_algebraMap (τ : H ≃ₐ[F] H) (z : MonoidAlgebra ℤ (H ≃ₐ[F] H)) :
    dyadicHiRingInvolution F H O τ (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) _ z) =
      algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) _ (groupRingInvolution ℤ (H ≃ₐ[F] H) z) := by
  induction z using MonoidAlgebra.induction_on with
  | of g =>
    rw [MonoidAlgebra.of_apply, groupRingInvolution_single,
      IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ (H ≃ₐ[F] H))
        (minusGroupRing O (H ≃ₐ[F] H) (cmConjAut F H)) (dyadicHiRingOver F H O τ)]
    change Ideal.Quotient.mk _ (minusGroupRingInvolution O (H ≃ₐ[F] H) (cmConjAut F H)
      (cmConjAut_mul_self F H) (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) _
        (MonoidAlgebra.single g (1 : ℤ)))) = _
    rw [minusGroupRingInvolution_algebraMap_single]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul r x hx =>
    have hcast : algebraMap ℤ (MonoidAlgebra ℤ (H ≃ₐ[F] H)) r =
        (r : MonoidAlgebra ℤ (H ≃ₐ[F] H)) := eq_intCast _ r
    have hgr : groupRingInvolution ℤ (H ≃ₐ[F] H) (r : MonoidAlgebra ℤ (H ≃ₐ[F] H)) = r := by
      simp [groupRingInvolution]
    simp only [Algebra.smul_def, hcast, map_mul, hgr, map_intCast, hx]

theorem dyadicHiRingInvolution_symm_eq_self (τ : H ≃ₐ[F] H) (r : dyadicHiRingOver F H O τ) :
    dyadicHiRingInvolution F H O τ (dyadicHiRingInvolution F H O τ r) = r := by
  induction r using Submodule.Quotient.induction_on with | _ r =>
  induction r using Submodule.Quotient.induction_on with | _ r =>
  change Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (groupRingInvolution O (H ≃ₐ[F] H)
    (groupRingInvolution O (H ≃ₐ[F] H) r))) = Ideal.Quotient.mk _ (Ideal.Quotient.mk _ r)
  congr 2
  induction r using MonoidAlgebra.induction_on with
  | of g =>
    rw [MonoidAlgebra.of_apply, groupRingInvolution_single, groupRingInvolution_single, inv_inv]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | smul a x hx =>
    simp only [Algebra.smul_def, map_mul] at hx ⊢
    have h1 : groupRingInvolution O (H ≃ₐ[F] H) (algebraMap O (MonoidAlgebra O (H ≃ₐ[F] H)) a) =
        algebraMap O (MonoidAlgebra O (H ≃ₐ[F] H)) a := by
      simp [Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def, groupRingInvolution]
    rw [h1, h1, hx]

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

omit [NumberField F] [IsTotallyReal F] [NumberField H] [IsCMField H] in
lemma monoidAlgebraBaseChangeHom_single (O : Type) [CommRing O] [Algebra ℤ_[2] O]
    (g : H ≃ₐ[F] H) (a : ℤ_[2]) :
    monoidAlgebraBaseChangeHom (F := F) (H := H) O (MonoidAlgebra.single g a) =
      MonoidAlgebra.single g (algebraMap ℤ_[2] O a) := by
  simp [monoidAlgebraBaseChangeHom, MonoidAlgebra.liftNC_single]

lemma minusGroupRingBaseChangeHom_algebraMap (O : Type) [CommRing O] [Algebra ℤ_[2] O]
    (z : MonoidAlgebra ℤ (H ≃ₐ[F] H)) :
    minusGroupRingBaseChangeHom (F := F) (H := H) O
        (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H))
          (minusGroupRing ℤ_[2] (H ≃ₐ[F] H) (cmConjAut F H)) z) =
      algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H))
        (minusGroupRing O (H ≃ₐ[F] H) (cmConjAut F H)) z := by
  induction z using MonoidAlgebra.induction_on with
  | of g =>
    rw [MonoidAlgebra.of_apply, algebraMap_minusGroupRing_single, algebraMap_minusGroupRing_single]
    change Ideal.Quotient.mk _ (monoidAlgebraBaseChangeHom (F := F) (H := H) O
      (MonoidAlgebra.single g (1 : ℤ_[2]))) = _
    rw [monoidAlgebraBaseChangeHom_single, map_one]
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul r x hx =>
    have hcast : ∀ n : ℤ, algebraMap ℤ (MonoidAlgebra ℤ (H ≃ₐ[F] H)) n = n := fun _ ↦ rfl
    simp only [Algebra.smul_def, map_mul, hcast, map_intCast, hx]

theorem annihilatorIdeal_le_comap_baseChange (O : Type) [CommRing O] [Algebra ℤ_[2] O]
    (τ : H ≃ₐ[F] H) :
    ∀ x ∈ annihilatorIdeal (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H))
      (minusGroupRing ℤ_[2] (H ≃ₐ[F] H) (cmConjAut F H)) (MonoidAlgebra.single τ (1 : ℤ) - 1)),
      Ideal.Quotient.mk
        (annihilatorIdeal (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H))
          (minusGroupRing O (H ≃ₐ[F] H) (cmConjAut F H)) (MonoidAlgebra.single τ (1 : ℤ) - 1)))
        (minusGroupRingBaseChangeHom (F := F) (H := H) O x) = 0 := by
  intro x hx
  rw [Ideal.Quotient.eq_zero_iff_mem]
  change algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) _ (MonoidAlgebra.single τ (1 : ℤ) - 1) *
    minusGroupRingBaseChangeHom (F := F) (H := H) O x = 0
  rw [← minusGroupRingBaseChangeHom_algebraMap (F := F) (H := H) O _, ← map_mul]
  have hx0 : algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H))
      (minusGroupRing ℤ_[2] (H ≃ₐ[F] H) (cmConjAut F H)) (MonoidAlgebra.single τ (1 : ℤ) - 1) *
      x = 0 := hx
  rw [hx0, map_zero]

/-- Base-change ring homomorphism `R_hi →+* R_hi(O)` (`BS2` L378). -/
def dyadicHiRingBaseChangeHom (O : Type) [CommRing O] [Algebra ℤ_[2] O] (τ : H ≃ₐ[F] H) :
    dyadicHiRing F H τ →+* dyadicHiRingOver F H O τ :=
  Ideal.Quotient.lift _
    ((Ideal.Quotient.mk _).comp (minusGroupRingBaseChangeHom (F := F) (H := H) O))
    (annihilatorIdeal_le_comap_baseChange O τ)

lemma padicInt_two_dvd_or_sub_one (c : ℤ_[2]) :
    (2 : ℤ_[2]) ∣ c ∨ (2 : ℤ_[2]) ∣ c - 1 := by
  have hv := ZMod.val_lt (PadicInt.toZModPow 1 c)
  have hmod : PadicInt.toZModPow 1 c = 0 ∨ PadicInt.toZModPow 1 c = 1 := by
    interval_cases h : (PadicInt.toZModPow 1 c).val
    · left; exact ZMod.val_injective 2 (by rw [h]; rfl)
    · right; exact ZMod.val_injective 2 (by rw [h]; rfl)
  rcases hmod with h0 | h1
  · left
    have hc : c ∈ RingHom.ker (PadicInt.toZModPow 1) := h0
    rwa [PadicInt.ker_toZModPow, pow_one, Ideal.mem_span_singleton] at hc
  · right
    have hc : c - 1 ∈ RingHom.ker (PadicInt.toZModPow 1) := by
      rw [RingHom.mem_ker, map_sub, map_one, h1, sub_self]
    rwa [PadicInt.ker_toZModPow, pow_one, Ideal.mem_span_singleton] at hc

lemma padicInt_two_not_isUnit : ¬ IsUnit (2 : ℤ_[2]) := by
  intro hu
  have h0 : PadicInt.toZModPow 1 (2 : ℤ_[2]) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, pow_one]
    exact Ideal.subset_span rfl
  exact not_isUnit_zero (h0 ▸ hu.map (PadicInt.toZModPow 1))

/-- Every finite `ℤ_[2]`-algebra that is a DVR has characteristic zero (`ℤ_[2] ↪ O₀`). -/
theorem charZero_of_finite_dvr_padic (O₀ : Type) [CommRing O₀] [IsDomain O₀]
    [IsDiscreteValuationRing O₀] [Algebra ℤ_[2] O₀] [Module.Finite ℤ_[2] O₀] :
    CharZero O₀ := by
  classical
  by_contra hcz
  rcases CharP.char_is_prime_or_zero O₀ (ringChar O₀) with hp | hz
  · have hp0 : (ringChar O₀ : O₀) = 0 := ringChar.Nat.cast_ringChar
    by_cases h2 : ringChar O₀ = 2
    · have htwo : (2 : O₀) = 0 := by simpa [h2] using hp0
      obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' ℤ_[2] O₀
      let g : (Fin n → ZMod 2) → O₀ := fun v ↦ ∑ i, (v i).val • f (Pi.single i 1)
      have hg : Function.Surjective g := by
        intro y
        obtain ⟨c, rfl⟩ := hf y
        refine ⟨fun i ↦ if (2 : ℤ_[2]) ∣ c i then 0 else 1, ?_⟩
        have hc : c = ∑ i, c i • Pi.single i (1 : ℤ_[2]) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [hc, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul]
        by_cases hci : (2 : ℤ_[2]) ∣ c i
        · simp only [hci, ↓reduceIte, ZMod.val_zero, zero_smul]
          obtain ⟨d, hd⟩ := hci
          rw [hd, Algebra.smul_def, map_mul, map_ofNat, htwo, zero_mul, zero_mul]
        · simp only [hci, ↓reduceIte, ZMod.val_one, one_smul]
          obtain ⟨d, hd⟩ := (padicInt_two_dvd_or_sub_one (c i)).resolve_left hci
          rw [eq_add_of_sub_eq' hd, Algebra.smul_def, map_add, map_one, map_mul, map_ofNat, htwo,
            zero_mul, add_zero, one_mul]
      have : Finite O₀ := Finite.of_surjective g hg
      exact IsDiscreteValuationRing.not_isField O₀ (Finite.isField_of_domain O₀)
    · have hndvd : ¬ (2 : ℤ_[2]) ∣ (ringChar O₀ : ℤ_[2]) := by
        rintro ⟨d, hd⟩
        have hmod : (ringChar O₀ : ZMod 2) = 0 := by
          have := congrArg (PadicInt.toZModPow 1) hd
          have h2z : PadicInt.toZModPow 1 (2 : ℤ_[2]) = 0 := by
            rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, pow_one]; exact Ideal.subset_span rfl
          simpa [map_mul, h2z] using this
        rw [ZMod.natCast_eq_zero_iff] at hmod
        exact h2 ((hp.eq_one_or_self_of_dvd 2 hmod).resolve_left (by norm_num)).symm
      have hne0 : (ringChar O₀ : ℤ_[2]) ≠ 0 := fun h0 ↦ hndvd (h0 ▸ dvd_zero _)
      have hval : ((ringChar O₀ : ℤ_[2])).valuation = 0 := by
        by_contra hne
        have hspec := PadicInt.unitCoeff_spec hne0
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne
        rw [hm, pow_succ'] at hspec
        exact hndvd ⟨(PadicInt.unitCoeff hne0 : ℤ_[2]) * 2 ^ m, by linear_combination hspec⟩
      have hu : IsUnit (ringChar O₀ : ℤ_[2]) := by
        have hspec := PadicInt.unitCoeff_spec hne0
        rw [hval, pow_zero, mul_one] at hspec
        rw [hspec]
        exact Units.isUnit _
      have huO : IsUnit (ringChar O₀ : O₀) := by
        simpa using hu.map (algebraMap ℤ_[2] O₀)
      rw [hp0] at huO
      exact not_isUnit_zero huO
  · apply hcz
    refine ⟨fun a b hab ↦ ?_⟩
    by_contra hne
    wlog hlt : b < a generalizing a b
    · exact this b a hab.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) hne)
    have hdiff : ((a - b : ℕ) : O₀) = 0 := by rw [Nat.cast_sub hlt.le, hab, sub_self]
    have hdvd := ringChar.dvd hdiff
    rw [hz, zero_dvd_iff] at hdvd
    omega

lemma algebraMap_padic_injective (O₀ : Type) [CommRing O₀] [IsDomain O₀]
    [IsDiscreteValuationRing O₀] [Algebra ℤ_[2] O₀] [Module.Finite ℤ_[2] O₀] :
    Function.Injective (algebraMap ℤ_[2] O₀) := by
  have := charZero_of_finite_dvr_padic O₀
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra ha0
  have ha' := congrArg (algebraMap ℤ_[2] O₀) (PadicInt.unitCoeff_spec ha0)
  rw [ha, map_mul, map_pow, map_natCast] at ha'
  have hu : IsUnit (algebraMap ℤ_[2] O₀ (PadicInt.unitCoeff ha0 : ℤ_[2])) :=
    (PadicInt.unitCoeff ha0).isUnit.map (algebraMap ℤ_[2] O₀)
  have hpow : (2 : O₀) ^ a.valuation = 0 := by
    simpa using (mul_eq_zero.mp ha'.symm).resolve_left hu.ne_zero
  exact pow_ne_zero a.valuation (by norm_num : (2 : O₀) ≠ 0) hpow

lemma two_not_isUnit_dvr_padic (O₀ : Type) [CommRing O₀] [IsDomain O₀]
    [IsDiscreteValuationRing O₀] [Algebra ℤ_[2] O₀] [Module.Finite ℤ_[2] O₀] :
    ¬ IsUnit (2 : O₀) := by
  intro ⟨u, hu⟩
  have hle : (⊤ : Submodule ℤ_[2] O₀) ≤ Ideal.span {(2 : ℤ_[2])} • (⊤ : Submodule ℤ_[2] O₀) := by
    intro x _
    have h1 : (2 : ℤ_[2]) • (x * (u⁻¹ : O₀ˣ).val) = x := by
      rw [Algebra.smul_def, map_ofNat, ← hu, mul_comm (u : O₀), mul_assoc, Units.inv_mul, mul_one]
    rw [← h1]
    exact Submodule.smul_mem_smul (Ideal.subset_span rfl) Submodule.mem_top
  have hjac : Ideal.span {(2 : ℤ_[2])} ≤ Ring.jacobson ℤ_[2] := by
    rw [Ideal.span_singleton_le_iff_mem, ← Ideal.jacobson_bot]
    exact IsLocalRing.maximalIdeal_le_jacobson ⊥ padicInt_two_not_isUnit
  have hbot := Submodule.eq_bot_of_le_smul_of_le_jacobson (Ideal.span {(2 : ℤ_[2])}) ⊤
    (Module.Finite.fg_top) hle hjac
  exact one_ne_zero ((Submodule.eq_bot_iff _).mp hbot 1 Submodule.mem_top)

end BaseChangeAndDescent

end Cor72AlgebraHelper

end Lib.BrumerStark.DyadicRibet
