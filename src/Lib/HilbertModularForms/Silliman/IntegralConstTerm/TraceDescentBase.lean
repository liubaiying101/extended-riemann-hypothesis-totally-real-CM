module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Lib.BrumerStark.Ribet.NonZeroDivisor
import Lib.HilbertModularForms.Silliman.DVRRoots
import Lib.HilbertModularForms.Silliman.IntegralConstTerm.LagrangeTrace
import Lib.HilbertModularForms.Silliman.PIDRetraction
import Mathlib.RingTheory.PiTensorProduct
import TauCeti.RingTheory.DiscreteValuationRing.IntegralClosure.Basic

/-!
# Unramified Cyclotomic DVR Extensions (`FT4` Base)

Constructs, for any finite `ℤ_[p]`-DVR `O` and `m > 0` with `Nat.Coprime m p`, the unramified
extension `UnramifiedCyclotomicExt p O m` (`O' = integralClosure O L`, primitive `m`-th root `ζ`,
`ιK : FractionRing O' →+* ℂ`, `t : O'` with `∑ σ, σ_O t = 1`, and trace retraction `πO : O' →ₗ[O] O`).
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman.IntegralConstTerm

open Lib.BrumerStark Lib.HilbertModularForms.Silliman
open scoped NumberField nonZeroDivisors

section UnramifiedTrace

variable {p : ℕ} [Fact p.Prime]

/-- Package of unramified root-of-unity extension `O'` of a finite `ℤ_[p]`-DVR `O` with `Gal(L/K)`
trace element `t : O'` satisfying `∑ σ, σ_O t = 1` and `O`-linear retraction `πO : O' →ₗ[O] O`. -/
structure UnramifiedCyclotomicExt (p : ℕ) [Fact p.Prime] (O : Type)
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O]
    (m : ℕ) where
  O' : Type
  [commRing : CommRing O']
  [isDomain : IsDomain O']
  [isDVR : IsDiscreteValuationRing O']
  [algPadic : Algebra ℤ_[p] O']
  [finPadic : Module.Finite ℤ_[p] O']
  [algO : Algebra O O']
  [tower : IsScalarTower ℤ_[p] O O']
  [finO : Module.Finite O O']
  ζ : O'
  hζ : IsPrimitiveRoot ζ m
  ιK : FractionRing O' →+* ℂ
  hιK_inj : Function.Injective ιK
  hιζ : ιK (algebraMap O' (FractionRing O') ζ) = Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
  Gal : Type
  [fintypeGal : Fintype Gal]
  [groupGal : Group Gal]
  act : Gal → (O' ≃ₐ[O] O')
  t : O'
  ht_trace : ∑ σ : Gal, act σ t = 1
  πO : O' →ₗ[O] O
  hπO_trace : ∀ a : O', algebraMap O O' (πO a) = ∑ σ : Gal, act σ (t * a)
  hπO_one : πO 1 = 1

attribute [instance] UnramifiedCyclotomicExt.commRing UnramifiedCyclotomicExt.isDomain
  UnramifiedCyclotomicExt.isDVR UnramifiedCyclotomicExt.algPadic UnramifiedCyclotomicExt.finPadic
  UnramifiedCyclotomicExt.algO UnramifiedCyclotomicExt.tower UnramifiedCyclotomicExt.finO
  UnramifiedCyclotomicExt.fintypeGal UnramifiedCyclotomicExt.groupGal

/-- Construct `UnramifiedCyclotomicExt p O m` for any `m > 0` with `Nat.Coprime m p`. -/
theorem exists_unramifiedCyclotomicExt (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O]
    {m : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m p) :
    Nonempty (UnramifiedCyclotomicExt p O m) := by
  classical
  let K := FractionRing O
  have hinjO : Function.Injective (algebraMap ℤ_[p] O) := Ribet.algebraMap_padicInt_injective_of_dvr
  have : CharZero O := ⟨fun a b h ↦ CharZero.cast_injective <| hinjO <| by simpa using h⟩
  have : CharZero K := ⟨fun a b h ↦ CharZero.cast_injective <|
    IsFractionRing.injective O K <| by simpa using h⟩
  let f : Polynomial K := Polynomial.X ^ m - 1
  let L := f.SplittingField
  let O' : Type := integralClosure O L
  have : IsAdicComplete (IsLocalRing.maximalIdeal O) O :=
    isAdicComplete_maximalIdeal_of_finite_padicInt (p := p) O
  have : HenselianRing O (IsLocalRing.maximalIdeal O) :=
    IsAdicComplete.henselianRing O (IsLocalRing.maximalIdeal O)
  have : IsDiscreteValuationRing O' :=
    TauCeti.integralClosure.isDiscreteValuationRing_fractionRing O L
  have : Module.Finite O O' := TauCeti.IsIntegralClosure.finite_of_isAdicComplete O K L O'
  let : Algebra ℤ_[p] O' := ((algebraMap O O').comp (algebraMap ℤ_[p] O)).toAlgebra
  have : IsScalarTower ℤ_[p] O O' := IsScalarTower.of_algebraMap_eq' rfl
  have : Module.Finite ℤ_[p] O' := Module.Finite.trans O O'
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero (m : L) := ⟨Nat.cast_ne_zero.mpr hm.ne'⟩
  have hsplit : Polynomial.Splits (f.map (algebraMap K L)) := Polynomial.SplittingField.splits f
  have hsep : (Polynomial.X ^ m - 1 : Polynomial L).Separable :=
    Polynomial.separable_X_pow_sub_C 1 (NeZero.ne (m : L)) one_ne_zero
  have hroots : ((Polynomial.X ^ m - 1 : Polynomial L).roots.toFinset).card = m := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
      (Polynomial.Splits.natDegree_eq_card_roots (by simpa [f] using hsplit)).symm,
      show (Polynomial.X ^ m - 1 : Polynomial L) = Polynomial.X ^ m - Polynomial.C 1 by simp,
      Polynomial.natDegree_X_pow_sub_C]
  have hpoly0 : (Polynomial.X ^ m - 1 : Polynomial L) ≠ 0 := by
    simpa using Polynomial.X_pow_sub_C_ne_zero hm (1 : L)
  let eR : rootsOfUnity m L ≃ (Polynomial.X ^ m - 1 : Polynomial L).roots.toFinset :=
    Equiv.ofBijective
      (fun u : rootsOfUnity m L ↦ ⟨((u : Lˣ) : L), by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly0, Polynomial.IsRoot.def,
          Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
          ← Units.val_pow_eq_pow_val, (mem_rootsOfUnity m _).mp u.2, Units.val_one, sub_self]⟩)
      ⟨fun u v huv ↦ Subtype.ext (Units.ext (congrArg Subtype.val huv)), fun ⟨x, hx⟩ ↦ by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly0, Polynomial.IsRoot.def,
          Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_one, sub_eq_zero] at hx
        have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, zero_pow hm.ne'] at hx; exact zero_ne_one hx
        exact ⟨⟨Units.mk0 x hx0, (mem_rootsOfUnity m _).mpr (Units.ext (by simpa using hx))⟩, rfl⟩⟩
  let _ : Fintype (rootsOfUnity m L) := Fintype.ofEquiv _ eR.symm
  have hcard : Fintype.card (rootsOfUnity m L) = m := by
    rw [Fintype.card_congr eR, Fintype.card_coe, hroots]
  obtain ⟨ξL, hξL⟩ := IsCyclic.exists_generator (α := rootsOfUnity m L)
  have hord_eq : orderOf ξL = m := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hξL, Nat.card_eq_fintype_card, hcard]
  have hprimL : IsPrimitiveRoot (((ξL : Lˣ) : L)) m :=
    ⟨by rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity m _).mp ξL.2, Units.val_one],
     fun l hl ↦ by
      rw [← hord_eq]
      refine orderOf_dvd_of_pow_eq_one (Subtype.ext (Units.ext ?_))
      simpa [Subgroup.coe_pow] using hl⟩
  let ζ₀ : O' := ⟨((ξL : Lˣ) : L),
    ⟨Polynomial.X ^ m - 1, Polynomial.monic_X_pow_sub_C 1 hm.ne', by simp [hprimL.pow_eq_one]⟩⟩
  have hprimO' : IsPrimitiveRoot ζ₀ m :=
    hprimL.of_map_of_injective (f := Subalgebra.val (integralClosure O L)) Subtype.val_injective
  let ζ := (exists_canonical_embedding_with_primRoot (p := p) O' hm hprimO').choose
  have hSpec := (exists_canonical_embedding_with_primRoot (p := p) O' hm hprimO').choose_spec
  let hζ : IsPrimitiveRoot ζ m := hSpec.choose
  let ιK := hSpec.choose_spec.choose
  have hιK_inj : Function.Injective ιK := hSpec.choose_spec.choose_spec.1
  have hιζ : ιK (algebraMap O' (FractionRing O') ζ) =
      Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) := hSpec.choose_spec.choose_spec.2
  have hζL : IsPrimitiveRoot (ζ : L) m :=
    hζ.map_of_injective (f := Subalgebra.val (integralClosure O L)) Subtype.val_injective
  have hadjoin : Algebra.adjoin K ({(ζ : L)} : Set L) = ⊤ := by
    rw [← Polynomial.SplittingField.adjoin_rootSet (f := f)]
    refine le_antisymm ?_ (Algebra.adjoin_le fun x hx ↦ ?_)
    · rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
      exact Algebra.subset_adjoin (Polynomial.mem_rootSet.mpr
        ⟨Polynomial.X_pow_sub_C_ne_zero hm (1 : K), by
          simp [f, Polynomial.aeval_def, hζL.pow_eq_one]⟩)
    · rw [Polynomial.mem_rootSet] at hx
      have hxm : x ^ m = 1 := by
        have := hx.2; simp [f, Polynomial.aeval_def, sub_eq_zero] at this; exact this
      obtain ⟨k, _, rfl⟩ := hζL.eq_pow_of_pow_eq_one hxm
      exact Subalgebra.pow_mem _ (Algebra.subset_adjoin rfl) k
  let act : (L ≃ₐ[K] L) → (O' ≃ₐ[O] O') := fun σ ↦
    { toFun := fun x ↦ ⟨σ x.1, x.2.map (σ.toAlgHom.restrictScalars O)⟩
      invFun := fun x ↦ ⟨σ.symm x.1, x.2.map (σ.symm.toAlgHom.restrictScalars O)⟩
      left_inv := fun x ↦ Subtype.ext (σ.symm_apply_apply x.1)
      right_inv := fun x ↦ Subtype.ext (σ.apply_symm_apply x.1)
      map_mul' := fun x y ↦ Subtype.ext (map_mul σ x.1 y.1)
      map_add' := fun x y ↦ Subtype.ext (map_add σ x.1 y.1)
      commutes' := fun r ↦ Subtype.ext (by
        change σ (algebraMap O L r) = algebraMap O L r
        rw [IsScalarTower.algebraMap_apply O K L r, AlgEquiv.commutes]) }
  have hact_inj : Function.Injective (fun σ : L ≃ₐ[K] L ↦ σ (ζ : L)) := fun σ₁ σ₂ h ↦ by
    apply AlgEquiv.ext; intro x
    have hx : x ∈ Algebra.adjoin K ({(ζ : L)} : Set L) := hadjoin ▸ Algebra.mem_top
    refine Algebra.adjoin_induction (fun y hy ↦ ?_) (fun k ↦ by simp)
      (fun _ _ _ _ h1 h2 ↦ by simp [h1, h2]) (fun _ _ _ _ h1 h2 ↦ by simp [h1, h2]) hx
    rcases hy with rfl; exact h
  let p'_O : O' := ∏ σ ∈ Finset.univ.erase (1 : L ≃ₐ[K] L), (ζ - act σ ζ)
  have hp'_unit : IsUnit p'_O :=
    isUnit_diff_prod_of_coprime (p := p) O act (fun _ _ ↦ rfl) hm hcop hζ hζL hact_inj
  let d := Fintype.card (L ≃ₐ[K] L)
  let u := hp'_unit.unit
  let t : O' := ζ ^ (d - 1) * (↑u⁻¹ : O')
  have ht_trace : ∑ σ : L ≃ₐ[K] L, act σ t = 1 := by
    apply Subtype.val_injective
    change (integralClosure O L).val (∑ σ : L ≃ₐ[K] L, act σ t) = (integralClosure O L).val 1
    rw [map_sum, map_one]
    have hterm : ∀ σ : L ≃ₐ[K] L, ((act σ t : O') : L) =
        (σ (ζ : L)) ^ (d - 1) / ∏ τ ∈ Finset.univ.erase σ, (σ (ζ : L) - τ (ζ : L)) := fun σ ↦ by
      have hact_p : ((act σ p'_O : O') : L) =
          ∏ τ ∈ Finset.univ.erase σ, (σ (ζ : L) - τ (ζ : L)) := by
        dsimp only [p'_O]
        change (integralClosure O L).val (act σ (∏ x ∈ Finset.univ.erase 1, (ζ - act x ζ))) = _
        rw [map_prod, map_prod]
        refine Finset.prod_bij (fun τ _ ↦ σ * τ) (fun τ hτ ↦ ?_) (fun _ _ _ _ h ↦ mul_left_cancel h)
          (fun ρ hρ ↦ ⟨σ⁻¹ * ρ, Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hρ).1
            (inv_mul_eq_one.mp h).symm, Finset.mem_univ _⟩, mul_inv_cancel_left σ ρ⟩)
          (fun τ _ ↦ ?_)
        · rw [Finset.mem_erase] at hτ ⊢
          exact ⟨fun h ↦ hτ.1 (mul_left_cancel (h.trans (mul_one σ).symm)), Finset.mem_univ _⟩
        · change σ ((ζ : L) - τ (ζ : L)) = σ (ζ : L) - (σ * τ) (ζ : L)
          simp [map_sub, AlgEquiv.mul_apply]
      have huσ : ((act σ p'_O : O') : L) * ((act σ (↑u⁻¹ : O') : O') : L) = 1 := by
        rw [← Subalgebra.coe_mul, ← map_mul]
        have : p'_O * (↑u⁻¹ : O') = 1 := u.mul_inv
        rw [this, map_one]; rfl
      rw [← hact_p, eq_div_iff (fun h0 ↦ by rw [h0, zero_mul] at huσ; exact zero_ne_one huσ)]
      calc ((act σ t : O') : L) * ((act σ p'_O : O') : L)
          = (integralClosure O L).val (act σ t * act σ p'_O) := rfl
        _ = (integralClosure O L).val (act σ (t * p'_O)) := by rw [← map_mul (act σ)]
        _ = (integralClosure O L).val (act σ (ζ ^ (d - 1))) := by
          congr 2; simp only [t, mul_assoc, show p'_O = (u : O') from rfl, u.inv_mul, mul_one]
        _ = (σ (ζ : L)) ^ (d - 1) := by
          rw [map_pow (act σ), map_pow (integralClosure O L).val]; rfl
    have hsum : (∑ σ : L ≃ₐ[K] L, ((act σ t : O') : L)) = 1 := by
      simp_rw [hterm]; exact sum_pow_div_prod_sub_eq_one hact_inj
    simpa using hsum
  have : IsGalois K L := {}
  have htr_mem : ∀ a : O', ∃ b : O, algebraMap O O' b = ∑ σ : L ≃ₐ[K] L, act σ (t * a) := by
    intro a
    let sL : L := ∑ σ : L ≃ₐ[K] L, σ ((t * a : O') : L)
    have hsL_fix : ∀ τ : L ≃ₐ[K] L, τ sL = sL := fun τ ↦ by
      dsimp only [sL]; rw [map_sum]
      exact Finset.sum_equiv (Equiv.mulLeft τ) (fun _ ↦ by simp) fun σ _ ↦ by
        simp [AlgEquiv.mul_apply]
    have hsL_K : sL ∈ Algebra.adjoin K (∅ : Set L) := by
      have hfix : sL ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[K] L)) := fun τ ↦ hsL_fix τ
      have htop : (⊥ : IntermediateField K L).fixingSubgroup = ⊤ := by ext σ; simp
      have hsL_bot : sL ∈ (⊥ : IntermediateField K L) := by
        rwa [← htop, IsGalois.fixedField_fixingSubgroup (⊥ : IntermediateField K L)] at hfix
      obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp hsL_bot
      rw [← hy]; exact Subalgebra.algebraMap_mem _ y
    obtain ⟨y, hy⟩ := Algebra.mem_bot.mp (by simpa using hsL_K)
    have hy_int : IsIntegral O y := by
      have hsL_eq : sL = (integralClosure O L).val (∑ σ : L ≃ₐ[K] L, act σ (t * a)) := by
        rw [map_sum]; rfl
      have hsL_int : IsIntegral O sL := by
        rw [hsL_eq]; exact (∑ σ : L ≃ₐ[K] L, act σ (t * a)).2
      obtain ⟨q, hqmon, hq0⟩ := hsL_int
      refine ⟨q, hqmon, ?_⟩
      apply (algebraMap K L).injective
      rw [map_zero, Polynomial.hom_eval₂, ← IsScalarTower.algebraMap_eq O K L, hy]
      exact hq0
    obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp hy_int
    refine ⟨b, Subtype.val_injective ?_⟩
    change algebraMap O L b = (integralClosure O L).val (∑ σ : L ≃ₐ[K] L, act σ (t * a))
    rw [map_sum]
    change algebraMap O L b = sL
    rw [IsScalarTower.algebraMap_apply O K L b, hb, hy]
  let πO : O' →ₗ[O] O :=
    { toFun := fun a ↦ (htr_mem a).choose
      map_add' := fun a₁ a₂ ↦ by
        apply algebraMap_injective_of_finite_padicInt (ℓ := p) (O := O) (O' := O')
        rw [map_add, (htr_mem (a₁ + a₂)).choose_spec, (htr_mem a₁).choose_spec,
          (htr_mem a₂).choose_spec, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun σ _ ↦ by rw [mul_add, map_add]
      map_smul' := fun r a ↦ by
        apply algebraMap_injective_of_finite_padicInt (ℓ := p) (O := O) (O' := O')
        rw [RingHom.id_apply, smul_eq_mul, map_mul, (htr_mem (r • a)).choose_spec,
          (htr_mem a).choose_spec, Algebra.smul_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun σ _ ↦ by rw [mul_left_comm, map_mul, AlgEquiv.commutes] }
  have hπO_trace : ∀ a : O', algebraMap O O' (πO a) = ∑ σ : L ≃ₐ[K] L, act σ (t * a) := fun a ↦
    (htr_mem a).choose_spec
  have hπO_one : πO 1 = 1 := by
    apply algebraMap_injective_of_finite_padicInt (ℓ := p) (O := O) (O' := O')
    rw [hπO_trace 1, mul_one, ht_trace, map_one]
  exact ⟨{ O', ζ, hζ, ιK, hιK_inj, hιζ, Gal := L ≃ₐ[K] L, act, t, ht_trace, πO, hπO_trace, hπO_one }⟩

end UnramifiedTrace

end Lib.HilbertModularForms.Silliman.IntegralConstTerm
