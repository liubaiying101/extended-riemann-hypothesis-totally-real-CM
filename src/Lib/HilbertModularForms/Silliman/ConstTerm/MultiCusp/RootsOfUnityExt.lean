module

public import Lib.HilbertModularForms.Geometry.Engine.FormalRingQ0Lat
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.LocalRing.Basic

/-!
# Roots-of-Unity Base Extension and Character Automorphisms

1. `charAut`: character automorphism on `FormalRingQ0Lat L₁ M_hi₁ ... U₂ ... O'` for
   characters `χ : Multiplicative (L₁ ⧸ L₀.comap L₁.subtype) →* O'ˣ`.
2. `exists_finite_free_roots_extension`: finite free integral-domain extension `O' / O` with
   `HasEnoughRootsOfUnity O' d_lat`.
-/

@[expose] public section

noncomputable section

open IsLocalRing NumberField
open Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp

section RootsOfUnityExt

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Character automorphism on `FormalRingQ0Lat L₁ M_hi₁ hL₁ U₂ hU₂ hUL₂ O'` for a character
`χ` of the finite quotient `L₁ / L₀` when `U₂` acts trivially on `L₁ / L₀`. -/
def charAut
    {L₀ L₁ : Submodule ℤ F} {M_hi₁ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL₁ : L₁ ≤ ((M_hi₁ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U₂ : Subgroup (𝓞 F)ˣ} {hU₂ : U₂ ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL₂ : ∀ u ∈ U₂, ∀ ν ∈ L₁, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₁}
    (hU₂_fix : ∀ u ∈ U₂, ∀ ν : L₁, (((u : (𝓞 F)ˣ) : F) * ν.1) - ν.1 ∈ L₀)
    {O' : Type*} [CommRing O']
    (χ : Multiplicative (L₁ ⧸ L₀.comap L₁.subtype) →* O'ˣ) :
    FormalRingQ0Lat L₁ M_hi₁ hL₁ U₂ hU₂ hUL₂ O' →+*
      FormalRingQ0Lat L₁ M_hi₁ hL₁ U₂ hU₂ hUL₂ O' where
  toFun f :=
    ⟨⟨⟨fun ν ↦ if hν : ν.1 ∈ L₁ then
        (χ (Multiplicative.ofAdd (Submodule.Quotient.mk (⟨ν.1, hν⟩ : L₁))) : O') * f.1.1.coeff ν
      else 0⟩,
    fun u ↦ by
      ext ν
      change (if hν' : (PosSupport.smulUnit u.1⁻¹ (inv_mem (hU₂ u.2)) ν).1 ∈ L₁ then
          (χ (Multiplicative.ofAdd (Submodule.Quotient.mk ⟨_, hν'⟩)) : O') *
            f.1.1.coeff (PosSupport.smulUnit u.1⁻¹ (inv_mem (hU₂ u.2)) ν) else 0) =
        (if hν : ν.1 ∈ L₁ then
          (χ (Multiplicative.ofAdd (Submodule.Quotient.mk ⟨ν.1, hν⟩)) : O') * f.1.1.coeff ν else 0)
      have hν_coeff := congrArg (fun g : FormalQSeries F M_hi₁ O' ↦ g.coeff ν) (f.1.2 u)
      change f.1.1.coeff (PosSupport.smulUnit u.1⁻¹ (inv_mem (hU₂ u.2)) ν) =
        f.1.1.coeff ν at hν_coeff
      have hmul_back : ((u.1 : (𝓞 F)ˣ) : F) *
          (PosSupport.smulUnit u.1⁻¹ (inv_mem (hU₂ u.2)) ν).1 = ν.1 := by
        change ((u.1 : (𝓞 F)ˣ) : F) * (((u.1⁻¹ : (𝓞 F)ˣ) : F) * ν.1) = ν.1
        rw [← mul_assoc, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, one_mul]
      by_cases hν : ν.1 ∈ L₁
      · have hν' : (PosSupport.smulUnit u.1⁻¹ (inv_mem (hU₂ u.2)) ν).1 ∈ L₁ :=
          hUL₂ u.1⁻¹ (inv_mem u.2) ν.1 hν
        rw [dite_eq_left hν', dite_eq_left hν, hν_coeff]
        have hq : Submodule.Quotient.mk (p := L₀.comap L₁.subtype)
            ⟨(PosSupport.smulUnit u.1⁻¹ (inv_mem (hU₂ u.2)) ν).1, hν'⟩ =
            Submodule.Quotient.mk ⟨ν.1, hν⟩ := by
          rw [Submodule.Quotient.eq, Submodule.mem_comap]
          have hsub := hU₂_fix u.1 u.2 ⟨_, hν'⟩
          rw [hmul_back] at hsub
          simpa only [AddSubgroupClass.coe_sub, Submodule.coe_subtype, neg_sub] using L₀.neg_mem hsub
        rw [hq]
      · have hν' : (PosSupport.smulUnit u.1⁻¹ (inv_mem (hU₂ u.2)) ν).1 ∉ L₁ := fun hm ↦
          hν (hmul_back ▸ hUL₂ u.1 u.2 _ hm)
        rw [dite_eq_right hν', dite_eq_right hν]⟩,
    fun ν hν ↦ by
      change (if h : ν.1 ∈ L₁ then _ else 0) = 0
      rw [dite_eq_right hν]⟩
  map_one' := by
    apply Subtype.ext; apply Subtype.ext; apply FormalQSeries.ext; funext ν
    change (if hν : ν.1 ∈ L₁ then _ * (1 : FormalQSeries F M_hi₁ O').coeff ν else 0) =
      (1 : FormalQSeries F M_hi₁ O').coeff ν
    by_cases h0 : ν = PosSupport.zero M_hi₁
    · subst h0
      have hz : (PosSupport.zero M_hi₁).1 ∈ L₁ := L₁.zero_mem
      rw [dite_eq_left hz]
      have hmk : (Submodule.Quotient.mk (⟨(PosSupport.zero M_hi₁).1, hz⟩ : L₁) :
          L₁ ⧸ L₀.comap L₁.subtype) = 0 := by
        rw [Submodule.Quotient.mk_eq_zero]; exact L₀.zero_mem
      rw [hmk, ofAdd_zero, map_one, Units.val_one, one_mul]
    · have hne : (1 : FormalQSeries F M_hi₁ O').coeff ν = 0 :=
        ite_eq_right_iff.mpr fun h ↦ absurd h h0
      rw [hne]; simp
  map_zero' := by
    apply Subtype.ext; apply Subtype.ext; apply FormalQSeries.ext; funext ν
    change (if hν : ν.1 ∈ L₁ then _ * (0 : O') else 0) = 0
    simp
  map_add' f g := by
    apply Subtype.ext; apply Subtype.ext; apply FormalQSeries.ext; funext ν
    change (if hν : ν.1 ∈ L₁ then _ * (f.1.1.coeff ν + g.1.1.coeff ν) else 0) =
      (if hν : ν.1 ∈ L₁ then _ * f.1.1.coeff ν else 0) +
      (if hν : ν.1 ∈ L₁ then _ * g.1.1.coeff ν else 0)
    by_cases hν : ν.1 ∈ L₁ <;> simp [hν, mul_add]
  map_mul' f g := by
    apply Subtype.ext; apply Subtype.ext; apply FormalQSeries.ext; funext ν
    change (if hν : ν.1 ∈ L₁ then
        (χ (Multiplicative.ofAdd (Submodule.Quotient.mk ⟨ν.1, hν⟩)) : O') *
          ∑ p ∈ posPairs M_hi₁ ν, f.1.1.coeff p.1 * g.1.1.coeff p.2 else 0) =
      ∑ p ∈ posPairs M_hi₁ ν,
        (if h1 : p.1.1 ∈ L₁ then
          (χ (Multiplicative.ofAdd (Submodule.Quotient.mk ⟨p.1.1, h1⟩)) : O') * f.1.1.coeff p.1 else 0) *
        (if h2 : p.2.1 ∈ L₁ then
          (χ (Multiplicative.ofAdd (Submodule.Quotient.mk ⟨p.2.1, h2⟩)) : O') * g.1.1.coeff p.2 else 0)
    by_cases hν : ν.1 ∈ L₁
    · rw [dite_eq_left hν, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      by_cases h1 : p.1.1 ∈ L₁
      · by_cases h2 : p.2.1 ∈ L₁
        · rw [dite_eq_left h1, dite_eq_left h2]
          have hadd : (Submodule.Quotient.mk (⟨p.1.1, h1⟩ : L₁) +
              Submodule.Quotient.mk ⟨p.2.1, h2⟩ : L₁ ⧸ L₀.comap L₁.subtype) =
              Submodule.Quotient.mk ⟨ν.1, hν⟩ := by
            rw [← Submodule.Quotient.mk_add, Submodule.Quotient.eq, Submodule.mem_comap]
            have hsum := FormalQSeries.mem_posPairs.mp hp
            change p.1.1 + p.2.1 - ν.1 ∈ L₀
            rw [hsum, sub_self]; exact L₀.zero_mem
          rw [← hadd, ofAdd_add, map_mul, Units.val_mul]
          ring
        · rw [dite_eq_right h2, g.2 p.2 h2, mul_zero, mul_zero, mul_zero]
      · rw [dite_eq_right h1, f.2 p.1 h1, zero_mul, mul_zero, zero_mul]
    · rw [dite_eq_right hν]
      symm; refine Finset.sum_eq_zero fun p hp ↦ ?_
      by_cases h1 : p.1.1 ∈ L₁
      · by_cases h2 : p.2.1 ∈ L₁
        · exfalso; apply hν
          rw [← FormalQSeries.mem_posPairs.mp hp]
          exact L₁.add_mem h1 h2
        · rw [dite_eq_right h2, mul_zero]
      · rw [dite_eq_right h1, zero_mul]

omit [Field F] [NumberField F] [NumberField.IsTotallyReal F] in
/-- Finite free integral-domain extension `O'` of a characteristic-`0` DVR `O` with enough
`d_lat`-th roots of unity. -/
lemma exists_finite_free_roots_extension
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    (d_lat : ℕ) (hd : 0 < d_lat) :
    ∃ (O' : Type) (_ : CommRing O') (_ : IsDomain O') (_ : Algebra O O'),
      Module.Finite O O' ∧ Module.Free O O' ∧ HasEnoughRootsOfUnity O' d_lat ∧
      Function.Injective (algebraMap O O') := by
  let K := FractionRing O
  have _ : CharZero K := IsFractionRing.charZero O
  let f_poly : Polynomial K := Polynomial.X ^ d_lat - 1
  have hsep : f_poly.Separable := by
    rw [Polynomial.separable_def']
    refine ⟨-1, Polynomial.C ((d_lat : K)⁻¹) * Polynomial.X, ?_⟩
    have hderiv : Polynomial.derivative f_poly =
        Polynomial.C (d_lat : K) * Polynomial.X ^ (d_lat - 1) := by
      simp [f_poly, Polynomial.derivative_sub, Polynomial.derivative_X_pow]
    rw [hderiv]
    calc (-1 : Polynomial K) * (Polynomial.X ^ d_lat - 1) +
          (Polynomial.C ((d_lat : K)⁻¹) * Polynomial.X) *
            (Polynomial.C (d_lat : K) * Polynomial.X ^ (d_lat - 1))
        = (-Polynomial.X ^ d_lat + 1) +
            (Polynomial.C ((d_lat : K)⁻¹) * Polynomial.C (d_lat : K)) *
              (Polynomial.X * Polynomial.X ^ (d_lat - 1)) := by ring
      _ = (-Polynomial.X ^ d_lat + 1) + Polynomial.X ^ d_lat := by
          rw [← Polynomial.C_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hd.ne'), map_one, one_mul,
            ← pow_succ', Nat.sub_add_cancel hd]
      _ = 1 := by ring
  let K' := f_poly.SplittingField
  have hsplits : (f_poly.map (algebraMap K K')).Splits := Polynomial.SplittingField.splits f_poly
  have hsep' : (f_poly.map (algebraMap K K')).Separable := hsep.map
  have hcard : (f_poly.map (algebraMap K K')).roots.card = d_lat := by
    rw [← hsplits.natDegree_eq_card_roots,
      Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap K K'))]
    simpa [f_poly] using Polynomial.natDegree_X_pow_sub_C (R := K) (n := d_lat) 1
  have hroots_fin_card : d_lat ≤ Nat.card (rootsOfUnity d_lat K') := by
    have _ : NeZero d_lat := ⟨hd.ne'⟩
    let S := (f_poly.map (algebraMap K K')).roots.toFinset
    have hS_card : S.card = d_lat := by
      rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep'), hcard]
    let toRoot (r : S) : rootsOfUnity d_lat K' := by
      have hr : Polynomial.IsRoot (f_poly.map (algebraMap K K')) r.1 :=
        (Polynomial.mem_roots hsep'.ne_zero).mp (Multiset.mem_toFinset.mp r.2)
      have hpow : (r.1 : K') ^ d_lat = 1 := by
        have := hr
        simp [f_poly, Polynomial.IsRoot.def, sub_eq_zero] at this
        exact this
      refine ⟨(IsUnit.of_pow_eq_one hpow hd.ne').unit, ?_⟩
      simp [mem_rootsOfUnity, ← Units.val_inj, hpow]
    have hinj : Function.Injective toRoot := fun a b hab ↦ Subtype.ext <| by
      have := congrArg (fun u : rootsOfUnity d_lat K' ↦ ((u : K'ˣ) : K')) hab
      simpa [toRoot] using this
    have hfin_roots : Finite (rootsOfUnity d_lat K') := by
      refine Finite.of_injective
        (fun u : rootsOfUnity d_lat K' ↦ (⟨((u : K'ˣ) : K'), Multiset.mem_toFinset.mpr
          ((Polynomial.mem_roots hsep'.ne_zero).mpr ?_)⟩ : S))
        fun a b hab ↦ Subtype.ext (Units.ext (congrArg Subtype.val hab))
      have hu : (((u : K'ˣ) : K') : K') ^ d_lat = 1 := by
        have hu' := (mem_rootsOfUnity d_lat (u : K'ˣ)).mp u.2
        rwa [← Units.val_inj, Units.val_pow_eq_pow_val, Units.val_one] at hu'
      simp [f_poly, Polynomial.IsRoot.def, hu]
    let _ : Fintype (rootsOfUnity d_lat K') := Fintype.ofFinite _
    calc d_lat = S.card := hS_card.symm
      _ = Fintype.card S := (Fintype.card_coe S).symm
      _ ≤ Fintype.card (rootsOfUnity d_lat K') := Fintype.card_le_of_injective toRoot hinj
      _ = Nat.card (rootsOfUnity d_lat K') := Nat.card_eq_fintype_card.symm
  have _ : NeZero d_lat := ⟨hd.ne'⟩
  have hroots_K' : HasEnoughRootsOfUnity K' d_lat := HasEnoughRootsOfUnity.of_card_le hroots_fin_card
  obtain ⟨ζ_K, hζ_K⟩ := @HasEnoughRootsOfUnity.exists_isPrimitiveRoot K' _ d_lat hroots_K'
  let O'_sub := Algebra.adjoin O ({ζ_K} : Set K')
  let O' : Type _ := O'_sub
  have hpow_mod (k : ℕ) : ζ_K ^ (k % d_lat) = ζ_K ^ k := by
    conv_rhs => rw [← Nat.mod_add_div k d_lat, pow_add, pow_mul, hζ_K.pow_eq_one, one_pow, mul_one]
  let S_sub : Submodule O K' := Submodule.span O (Set.range fun i : Fin d_lat ↦ ζ_K ^ (i : ℕ))
  have hO'_le_S : ∀ x : K', x ∈ O'_sub → x ∈ S_sub := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff.mp hy, ← pow_one ζ_K, ← hpow_mod 1]
      exact Submodule.subset_span ⟨⟨1 % d_lat, Nat.mod_lt 1 hd⟩, rfl⟩
    | algebraMap r =>
      have h1 : ζ_K ^ ((⟨0, hd⟩ : Fin d_lat) : ℕ) = 1 := pow_zero ζ_K
      have hmem1 : (1 : K') ∈ S_sub := h1 ▸ Submodule.subset_span ⟨⟨0, hd⟩, rfl⟩
      rw [Algebra.algebraMap_eq_smul_one]
      exact S_sub.smul_mem r hmem1
    | add x y _ _ hx hy => exact S_sub.add_mem hx hy
    | mul x y _ _ hx hy =>
      refine Submodule.span_induction (fun z hz ↦ ?_) (by rw [zero_mul]; exact S_sub.zero_mem)
        (fun a b _ _ ha hb ↦ by rw [add_mul]; exact S_sub.add_mem ha hb)
        (fun c a _ ha ↦ by rw [smul_mul_assoc]; exact S_sub.smul_mem c ha) hx
      obtain ⟨i, rfl⟩ := hz
      refine Submodule.span_induction (fun w hw ↦ ?_) (by rw [mul_zero]; exact S_sub.zero_mem)
        (fun a b _ _ ha hb ↦ by rw [mul_add]; exact S_sub.add_mem ha hb)
        (fun c a _ ha ↦ by rw [mul_smul_comm]; exact S_sub.smul_mem c ha) hy
      obtain ⟨j, rfl⟩ := hw
      rw [← pow_add, ← hpow_mod ((i : ℕ) + (j : ℕ))]
      exact Submodule.subset_span ⟨⟨((i : ℕ) + (j : ℕ)) % d_lat, Nat.mod_lt _ hd⟩, rfl⟩
  let ζ : O' := ⟨ζ_K, Algebra.subset_adjoin rfl⟩
  have hfin_O' : Module.Finite O O' := by
    refine Module.finite_def.mpr ⟨Finset.univ.image (fun i : Fin d_lat ↦ ζ ^ (i : ℕ)), ?_⟩
    refine Submodule.eq_top_iff'.mpr fun ⟨x, hx⟩ ↦ ?_
    have hxS := hO'_le_S x hx
    rw [Submodule.mem_span_range_iff_exists_fun] at hxS
    obtain ⟨c, hc⟩ := hxS
    have hsum : (⟨x, hx⟩ : O') = ∑ i : Fin d_lat, c i • (ζ ^ (i : ℕ)) := by
      apply Subtype.ext
      change x = O'_sub.val (∑ i : Fin d_lat, c i • (ζ ^ (i : ℕ)))
      rw [map_sum]
      simp_rw [map_smul, map_pow]
      exact hc.symm
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr
        (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  have hinj_alg : Function.Injective (algebraMap O O') := fun a b hab ↦ by
    have hK := congrArg (fun u : O' ↦ (u : K')) hab
    change algebraMap O K' a = algebraMap O K' b at hK
    rw [IsScalarTower.algebraMap_eq O K K'] at hK
    exact IsFractionRing.injective O K ((algebraMap K K').injective hK)
  have htors : Module.IsTorsionFree O O' :=
    { isSMulRegular r hr x y hxy := by
        dsimp only at hxy
        have hr0 : r ≠ 0 := hr.ne_zero
        have hO'0 : algebraMap O O' r ≠ 0 := fun h ↦ hr0 (hinj_alg (by rwa [map_zero]))
        rw [Algebra.smul_def, Algebra.smul_def] at hxy
        exact mul_left_cancel₀ hO'0 hxy }
  have hfree_O' : Module.Free O O' := Module.free_of_finite_type_torsion_free'
  have hζ : IsPrimitiveRoot ζ d_lat := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨Subtype.ext (by rw [SubmonoidClass.coe_pow]; exact hζ_K.pow_eq_one), fun l hl ↦ ?_⟩
    have hl' := congrArg Subtype.val hl
    rw [SubmonoidClass.coe_pow] at hl'
    exact hζ_K.dvd_of_pow_eq_one l hl'
  have hroots_O' : HasEnoughRootsOfUnity O' d_lat :=
    { prim := ⟨ζ, hζ⟩, cyc := rootsOfUnity.isCyclic O' d_lat }
  exact ⟨O', inferInstance, inferInstance, inferInstance, hfin_O', hfree_O', hroots_O', hinj_alg⟩

end RootsOfUnityExt

end Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
