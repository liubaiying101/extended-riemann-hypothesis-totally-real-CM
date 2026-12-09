module

public import Lib.HilbertModularForms.Eisenstein.Analytic.RayCharTateBridge
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.PiTensorProduct

/-!
# Identification of Tate root number with `rayCharGaussSum`

Expresses `(toAlpoge χ).rootNumber` directly in terms of `rayCharGaussSum χ` and the archimedean
sign factors `(-i)^{q_w}`.
-/

@[expose] public section
noncomputable section

open Complex Filter IsDedekindDomain NumberField TauCeti.GlobalNumberFields
open GroundTheory.Global (finiteAdelicChar finiteFourier finiteAdeleMeasure idealFiniteAdeles
  idealUnit differentUnit cosetIndicator differentExp mem_idealFiniteAdeles finiteInvDifferent
  mem_localInvDifferent_iff_valued)
open GroundTheory.Global.IdeleGroup (ofFinite)
open scoped nonZeroDivisors NumberField NumberField.AdeleRing Classical

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem rootNumber_eq_rayCharGaussSum {𝔫 : (Ideal (𝓞 F))⁰}
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) :
    (toAlpoge χ).rootNumber =
      (∏ w : {w : InfinitePlace F // w.IsReal}, (-Complex.I) ^ (charSign χ w).val) *
        ((Ideal.absNorm (finiteConductor0 χ).1 : ℂ) ^ (-(1 / 2 : ℂ))) * rayCharGaussSum χ := by
  set χa := toAlpoge χ; set 𝔣 := finiteConductor0 χ; set δ := χa.conductorDifferentIdele
  set 𝔡Inv := TauCeti.HilbertModular.polarizationCoordinateIdeal (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
  set I : Submodule (𝓞 F) F := ((((FractionalIdeal.mk0 F 𝔣)⁻¹ * 𝔡Inv : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F)
  set J : Submodule (𝓞 F) I := (((𝔡Inv : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F)).comap I.subtype
  set 𝔣u := idealUnit χa.conductor χa.conductor_ne_bot; set H := idealFiniteAdeles 𝔣u
  set K₀ := idealFiniteAdeles (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
  have hcond : χa.conductor = 𝔣.1 := toAlpoge_conductor_eq χ
  have h𝔡 : 𝔡Inv = differentUnit⁻¹ := polarization_one_eq_inv_differentUnit
  have hδv := χa.valued_of_toFractionalIdeal_eq χa.toFractionalIdeal_conductorDifferentIdele
  have hmul_mem : ∀ (N : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (y : 𝔸ᶠ[F]),
      (δ : 𝔸ᶠ[F]) * y ∈ idealFiniteAdeles N ↔ y ∈ idealFiniteAdeles ((𝔣u * differentUnit)⁻¹ * N) := fun N y ↦ by
    refine forall_congr' fun v ↦ ?_
    have hcnt : -FractionalIdeal.count F v (((𝔣u * differentUnit)⁻¹ * N : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) =
        (χa.condExp v + differentExp v) + (-FractionalIdeal.count F v (N : FractionalIdeal (𝓞 F)⁰ F)) := by
      rw [Units.val_mul, FractionalIdeal.count_mul F v (Units.ne_zero _) (Units.ne_zero _),
        Units.val_inv_eq_inv_val, FractionalIdeal.count_inv, Units.val_mul,
        FractionalIdeal.count_mul F v (Units.ne_zero _) (Units.ne_zero _)]
      change -( -(χa.condExp v + differentExp v) + _) = _; ring
    change Valued.v ((δ : 𝔸ᶠ[F]) v * y v) ≤ _ ↔ _
    rw [map_mul, hδv, hcnt, WithZero.exp_add]
    exact ⟨fun h ↦ by calc Valued.v (y v) = WithZero.exp (χa.condExp v + differentExp v) * (WithZero.exp (-(χa.condExp v + differentExp v)) * Valued.v (y v)) := by rw [← mul_assoc, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero, one_mul]
        _ ≤ _ := mul_le_mul' le_rfl h,
      fun h ↦ by calc WithZero.exp (-(χa.condExp v + differentExp v)) * Valued.v (y v) ≤ WithZero.exp (-(χa.condExp v + differentExp v)) * (WithZero.exp (χa.condExp v + differentExp v) * _) := mul_le_mul' le_rfl h
        _ = _ := by rw [← mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul]⟩
  have hIeq : (FractionalIdeal.mk0 F 𝔣)⁻¹ * 𝔡Inv = (𝔣u * differentUnit)⁻¹ * 1 := by
    rw [mul_one, mul_inv, h𝔡]; congr 1
    exact congrArg Inv.inv (Units.ext (by dsimp only [𝔣u, idealUnit]; simp [hcond]))
  have hJeq : 𝔡Inv = (𝔣u * differentUnit)⁻¹ * 𝔣u := by rw [h𝔡, mul_inv, mul_right_comm, inv_mul_cancel, one_mul]
  have hmemI : ∀ x : F, x ∈ I ↔ (δ : 𝔸ᶠ[F]) * algebraMap F 𝔸ᶠ[F] x ∈ K₀ := fun x ↦ by rw [hmul_mem, ← hIeq, algebraMap_mem_idealFiniteAdeles_iff]; rfl
  have hmemJ : ∀ x : I, x ∈ J ↔ (δ : 𝔸ᶠ[F]) * algebraMap F 𝔸ᶠ[F] x.1 ∈ H := fun x ↦ by rw [hmul_mem, ← hJeq, algebraMap_mem_idealFiniteAdeles_iff]; rfl
  let rep (q : I ⧸ J) : 𝔸ᶠ[F] := (δ : 𝔸ᶠ[F]) * algebraMap F 𝔸ᶠ[F] (Quotient.out q : I).1
  let φ : I ⧸ J → 𝔸ᶠ[F] ⧸ H := fun q ↦ QuotientAddGroup.mk (rep q)
  have hφ_mk : ∀ x : I, φ (Submodule.Quotient.mk x) = QuotientAddGroup.mk ((δ : 𝔸ᶠ[F]) * algebraMap F 𝔸ᶠ[F] x.1) := fun x ↦ by
    rw [QuotientAddGroup.eq, ← sub_eq_neg_add, ← mul_sub, ← map_sub]
    exact (hmemJ (x - Quotient.out (Submodule.Quotient.mk x : I ⧸ J))).mp (by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub,
        show (Submodule.Quotient.mk (Quotient.out (Submodule.Quotient.mk x : I ⧸ J)) : I ⧸ J) = Submodule.Quotient.mk x from Quotient.out_eq _, sub_self])
  have hφ_inj : Function.Injective φ := fun q₁ q₂ h ↦ by
    obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective J q₁; obtain ⟨x₂, rfl⟩ := Submodule.Quotient.mk_surjective J q₂
    rw [hφ_mk, hφ_mk, QuotientAddGroup.eq, ← sub_eq_neg_add, ← mul_sub, ← map_sub] at h
    exact (Submodule.Quotient.eq J).mpr (neg_mem_iff.mp (by simpa [neg_sub] using (hmemJ (x₂ - x₁)).mpr h))
  have hHleK : H ≤ K₀ := fun h hh v ↦ (hh v).trans (by
    rw [Units.val_one, FractionalIdeal.count_one, neg_zero, WithZero.exp_le_exp]
    change -χa.condExp v ≤ 0; rw [χa.condExp_eq]; linarith [Nat.cast_nonneg (α := ℤ) (multiplicity v.asIdeal χa.conductor)])
  have hφ_range : Set.range φ = (QuotientAddGroup.mk : 𝔸ᶠ[F] → 𝔸ᶠ[F] ⧸ H) '' (K₀ : Set 𝔸ᶠ[F]) := by
    ext z; constructor
    · rintro ⟨q, rfl⟩; exact ⟨rep q, (hmemI _).mp (Quotient.out q : I).2, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, hx⟩ := GroundTheory.Global.exists_sub_mem_finiteInvDifferent (((δ⁻¹ : (𝔸ᶠ[F])ˣ) : 𝔸ᶠ[F]) * y)
      have hyx : y - (δ : 𝔸ᶠ[F]) * algebraMap F 𝔸ᶠ[F] x ∈ H := by
        rw [show y - (δ : 𝔸ᶠ[F]) * algebraMap F 𝔸ᶠ[F] x = (δ : 𝔸ᶠ[F]) * ((((δ⁻¹ : (𝔸ᶠ[F])ˣ) : 𝔸ᶠ[F]) * y) - algebraMap F 𝔸ᶠ[F] x) by rw [mul_sub, ← mul_assoc, Units.mul_inv, one_mul], hmul_mem, ← hJeq]
        intro v; have hxv := (mem_localInvDifferent_iff_valued v _).mp (hx v)
        rwa [h𝔡, Units.val_inv_eq_inv_val, FractionalIdeal.count_inv, neg_neg]
      refine ⟨Submodule.Quotient.mk ⟨x, (hmemI x).mpr (by simpa using sub_mem hy (hHleK hyx))⟩, ?_⟩
      rw [hφ_mk, QuotientAddGroup.eq, ← sub_eq_neg_add]; exact hyx
  have : DiscreteTopology (𝔸ᶠ[F] ⧸ H) := QuotientAddGroup.discreteTopology (GroundTheory.Global.isOpen_idealFiniteAdeles 𝔣u)
  have : Finite (Set.range φ) := (hφ_range ▸ ((GroundTheory.Global.isCompact_idealFiniteAdeles 1).image continuous_quotient_mk').finite_of_discrete).to_subtype
  have : Finite (I ⧸ J) := Finite.of_injective (Set.rangeFactorization φ) fun _ _ h ↦ hφ_inj (congrArg Subtype.val h)
  let : Fintype (I ⧸ J) := Fintype.ofFinite (I ⧸ J)
  let g : 𝔸ᶠ[F] → ℂ := fun x ↦ χa.finiteTestFun x * (finiteAdelicChar F (x * ((δ⁻¹ : (𝔸ᶠ[F])ˣ) : 𝔸ᶠ[F])) : ℂ)
  have hg_inv : ∀ x, ∀ h ∈ H, g (x + h) = g x := fun x h hh ↦ by
    have hψ : finiteAdelicChar F (h * ((δ⁻¹ : (𝔸ᶠ[F])ˣ) : 𝔸ᶠ[F])) = 1 :=
      GroundTheory.Global.finiteAdelicChar_eq_one_of_mem fun v ↦ by
        have hv := (show h * ((δ⁻¹ : (𝔸ᶠ[F])ˣ) : 𝔸ᶠ[F]) ∈ idealFiniteAdeles 𝔡Inv by rw [hJeq, ← hmul_mem, mul_comm, mul_assoc, Units.inv_mul, mul_one]; exact hh) v
        rw [mem_localInvDifferent_iff_valued]; rwa [h𝔡, Units.val_inv_eq_inv_val, FractionalIdeal.count_inv, neg_neg] at hv
    simp only [g, χa.finiteTestFun_add x hh, add_mul, AddChar.map_add_eq_mul, hψ, mul_one]
  have hg_eq : g = ∑ q : I ⧸ J, g (rep q) • cosetIndicator 𝔣u (rep q) := by
    funext x; rw [Finset.sum_apply]; simp only [Pi.smul_apply, smul_eq_mul, GroundTheory.Global.cosetIndicator_apply]
    by_cases hxK : x ∈ K₀
    · obtain ⟨q₀, hq₀⟩ : (QuotientAddGroup.mk x : 𝔸ᶠ[F] ⧸ H) ∈ Set.range φ := hφ_range ▸ ⟨x, hxK, rfl⟩
      rw [Finset.sum_eq_single q₀]
      · have hd : x - rep q₀ ∈ H := by rwa [QuotientAddGroup.eq, ← sub_eq_neg_add] at hq₀
        rw [ite_eq_left hd, mul_one]; simpa [add_sub_cancel] using hg_inv (rep q₀) (x - rep q₀) hd
      · intro q _ hq; rw [ite_eq_right, mul_zero]; intro hd
        exact hq (hφ_inj (((QuotientAddGroup.eq (s := H)).mpr (by rwa [← sub_eq_neg_add])).trans hq₀.symm))
      · exact fun h ↦ absurd (Finset.mem_univ q₀) h
    · rw [show g x = 0 from by
        rw [mem_idealFiniteAdeles] at hxK; push Not at hxK; obtain ⟨v, hv⟩ := hxK
        simp only [Units.val_one, FractionalIdeal.count_one, neg_zero, WithZero.exp_zero] at hv; simp [g, χa.finiteTestFun_eq_zero hv]]
      exact (Finset.sum_eq_zero fun q _ ↦ by
        rw [ite_eq_right, mul_zero]; intro hd
        exact hxK (by have h := add_mem (hHleK hd) ((hmemI _).mp (Quotient.out q : I).2); dsimp only [rep] at hd; simpa [rep, sub_add_cancel] using h)).symm
  have hF0 : finiteFourier F χa.finiteTestFun (((δ⁻¹ : (𝔸ᶠ[F])ˣ) : 𝔸ᶠ[F])) =
      ((finiteAdeleMeasure F H).toReal : ℂ) * ∑ q : I ⧸ J, g (rep q) := by
    rw [show finiteFourier F χa.finiteTestFun _ = finiteFourier F g 0 by simp [finiteFourier, g]]
    conv_lhs => rw [hg_eq]
    have hsum : ∀ s : Finset (I ⧸ J), finiteFourier F (∑ q ∈ s, g (rep q) • cosetIndicator 𝔣u (rep q)) 0 =
        ((finiteAdeleMeasure F H).toReal : ℂ) * ∑ q ∈ s, g (rep q) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp [GroundTheory.Global.finiteFourier_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha,
          GroundTheory.Global.finiteFourier_add
            (GroundTheory.Global.integrable_of_mem_finiteSchwartzBruhat (Submodule.smul_mem _ _ (GroundTheory.Global.cosetIndicator_mem_finiteSchwartzBruhat _ _)))
            (GroundTheory.Global.integrable_of_mem_finiteSchwartzBruhat (Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _ (GroundTheory.Global.cosetIndicator_mem_finiteSchwartzBruhat _ _))),
          Pi.add_apply, GroundTheory.Global.finiteFourier_smul, Pi.smul_apply, smul_eq_mul,
          GroundTheory.Global.finiteFourier_cosetIndicator, ih]
        simp only [H, mul_zero, AddChar.map_zero_eq_one, Circle.coe_one, mul_one,
          Set.indicator_of_mem (zero_mem _), Pi.one_apply]
        ring
    exact hsum Finset.univ
  have hsum_eq : (χa.toIdele (ofFinite δ) : ℂ) * ∑ q : I ⧸ J, g (rep q) = rayCharGaussSum χ := by
    rw [Finset.mul_sum, rayCharGaussSum, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    set α : F := (Quotient.out q : I).1
    have hψ : (finiteAdelicChar F (rep q * ((δ⁻¹ : (𝔸ᶠ[F])ˣ) : 𝔸ᶠ[F])) : ℂ) =
        Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F α : ℚ) : ℂ)) := by
      rw [show rep q * ((δ⁻¹ : (𝔸ᶠ[F])ˣ) : 𝔸ᶠ[F]) = algebraMap F 𝔸ᶠ[F] α by dsimp only [rep]; rw [mul_comm (δ : 𝔸ᶠ[F]), mul_assoc, Units.mul_inv, mul_one],
        GroundTheory.Global.finiteAdelicChar_apply, GroundTheory.Global.adelicChar_eq (k := α) _ (by simp),
        GroundTheory.Global.finiteAdeleInr_fst, zero_sub, map_neg (GroundTheory.Global.infiniteTrace F), neg_neg,
        GroundTheory.Global.infiniteTrace_algebraMap, Real.fourierChar_apply', Circle.coe_exp]
      congr 1; push_cast; ring
    dsimp only [g]
    rw [hψ, ← mul_assoc, mul_comm (χa.toIdele (ofFinite δ) : ℂ), evalSignedChar_eq_finiteTestFun_mul_toIdele χ (Quotient.out q : I).2]
  have harch : (∏ w : InfinitePlace F, (-Complex.I) ^ (χa.infiniteWeight w).natAbs) =
      ∏ w : {w : InfinitePlace F // w.IsReal}, (-Complex.I) ^ (charSign χ w).val :=
    Fintype.prod_equiv (Equiv.subtypeUnivEquiv NumberField.IsTotallyReal.isReal).symm _ _ fun w ↦ by
      rw [show χa.infiniteWeight w = ((charSign χ ⟨w, NumberField.IsTotallyReal.isReal w⟩).val : ℤ) from
        congrArg Prod.fst (toAlpoge_infiniteParams_eq χ w), Int.natAbs_natCast]; rfl
  have hvol : ((finiteAdeleMeasure F H).toReal : ℂ) * (χa.discrNormConductor : ℂ) ^ (1 / 2 : ℂ) =
      (Ideal.absNorm 𝔣.1 : ℂ) ^ (-(1 / 2 : ℂ)) := by
    have hDpos : (0 : ℝ) < |(discr F : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero F))
    have hNpos : (0 : ℝ) < (Ideal.absNorm 𝔣.1 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr 𝔣.2))
    have hsqD : (NNReal.sqrt ‖discr F‖₊ : ℝ) = |(discr F : ℝ)| ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (NNReal.coe_nonneg _), ← NNReal.coe_pow, NNReal.sq_sqrt, coe_nnNorm, Int.norm_eq_abs]
    have hNabs : (FractionalIdeal.absNorm (𝔣u : FractionalIdeal (𝓞 F)⁰ F) : ℝ) = (Ideal.absNorm 𝔣.1 : ℝ) := by
      change ((FractionalIdeal.absNorm (χa.conductor : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) = _
      rw [FractionalIdeal.coeIdeal_absNorm, hcond]; simp
    have hDne : ((|(discr F : ℝ)| : ℝ) : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := by
      rw [← show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by norm_num, ← ofReal_cpow hDpos.le]
      exact ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hDpos _).ne'
    have hNne : (Ideal.absNorm 𝔣.1 : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
    rw [GroundTheory.Global.finiteAdeleMeasure_idealFiniteAdeles_toReal, hNabs, hsqD,
      GroundTheory.Global.HeckeCharacter.discrNormConductor, hcond, ofReal_mul, ofReal_mul, ofReal_inv, ofReal_inv,
      ofReal_cpow hDpos.le, Complex.ofReal_mul_cpow hDpos.le, ofReal_natCast,
      show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by norm_num]
    set D : ℂ := ((|(discr F : ℝ)| : ℝ) : ℂ) ^ (1 / 2 : ℂ)
    rw [show (Ideal.absNorm 𝔣.1 : ℂ)⁻¹ * D⁻¹ * (D * (Ideal.absNorm 𝔣.1 : ℂ) ^ (1 / 2 : ℂ)) =
        (D⁻¹ * D) * ((Ideal.absNorm 𝔣.1 : ℂ)⁻¹ * (Ideal.absNorm 𝔣.1 : ℂ) ^ (1 / 2 : ℂ)) by ring,
      inv_mul_cancel₀ hDne, one_mul, ← cpow_neg_one, ← cpow_add _ _ hNne]; congr 1; ring
  rw [GroundTheory.Global.HeckeCharacter.rootNumber, GroundTheory.Global.HeckeCharacter.fourierConst,
    harch, hF0, ← hsum_eq, ← hvol]; ring

end Lib.HilbertModularForms
