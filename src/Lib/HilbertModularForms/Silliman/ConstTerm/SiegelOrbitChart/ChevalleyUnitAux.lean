module

public import Lib.ClassField.Places.GaloisDefs
public import Lib.HilbertModularForms.Analytic.HalfSpace
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.Tactic.TypeStar

/-!
# Auxiliary Lemmas for Chevalley's Congruence Unit Theorem

1. `finite_units_quot_pow`: `(𝓞 F)ˣ ⧸ ((𝓞 F)ˣ)^m` is finite for every `m > 0`.
2. `finite_totallyPositiveIntegerUnits_quot_pow`: finiteness of the quotient of totally positive
   units modulo `m`-th powers.
3. `not_fourth_power_in_cyclotomic`: if `F` is totally real and `w₀ ∈ (𝓞 F)ˣ` is positive at some
   real place and not a square in `(𝓞 F)ˣ`, then `w₀` is not a 4th power in `F(ζ_{2^(j+2)})`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain NumberField NumberField.InfinitePlace
open Lib.HilbertModularForms
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart

section ChevalleyUnitAux

variable {F : Type} [Field F] [NumberField F]

/-- By Dirichlet's unit theorem, `(𝓞 F)ˣ ⧸ ((𝓞 F)ˣ)^m` is finite for every `m > 0`. -/
theorem finite_units_quot_pow (F : Type*) [Field F] [NumberField F] {m : ℕ} (hm : 0 < m) :
    Finite ((𝓞 F)ˣ ⧸ (powMonoidHom m : (𝓞 F)ˣ →* (𝓞 F)ˣ).range) := by
  let S := (powMonoidHom m : (𝓞 F)ˣ →* (𝓞 F)ˣ).range
  refine Finite.of_surjective
    (fun p : NumberField.Units.torsion F × (Fin (NumberField.Units.rank F) → Fin m) ↦
      (QuotientGroup.mk (p.1.1 * ∏ i, NumberField.Units.fundSystem F i ^ (p.2 i : ℕ)) :
        (𝓞 F)ˣ ⧸ S)) fun q ↦ ?_
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨⟨ζ, e⟩, hx, -⟩ := NumberField.Units.exist_unique_eq_mul_prod F x
  have hmZ : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm
  let r : Fin (NumberField.Units.rank F) → Fin m := fun i ↦
    ⟨(e i % (m : ℤ)).toNat, by
      have h1 : 0 ≤ e i % (m : ℤ) := Int.emod_nonneg (e i) hmZ.ne'
      have h2 : e i % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos (e i) hmZ
      omega⟩
  refine ⟨⟨ζ, r⟩, QuotientGroup.eq.mpr ⟨∏ i, NumberField.Units.fundSystem F i ^ (e i / (m : ℤ)), ?_⟩⟩
  have hprod : ∏ i, (NumberField.Units.fundSystem F i ^ (r i : ℕ) *
      (NumberField.Units.fundSystem F i ^ (e i / (m : ℤ))) ^ m) =
      ∏ i, NumberField.Units.fundSystem F i ^ (e i) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hrem : ((r i : ℕ) : ℤ) = e i % (m : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg (e i) hmZ.ne')
    have hdiv : (m : ℤ) * (e i / (m : ℤ)) + e i % (m : ℤ) = e i :=
      Int.mul_ediv_add_emod (e i) (m : ℤ)
    rw [← zpow_natCast, ← zpow_natCast (_ ^ _), ← zpow_mul, ← zpow_add, hrem,
      mul_comm (e i / (m : ℤ)) (m : ℤ), add_comm, hdiv]
  change (∏ i, NumberField.Units.fundSystem F i ^ (e i / (m : ℤ))) ^ m = _
  dsimp only
  rw [show x = (ζ.1 * ∏ i, NumberField.Units.fundSystem F i ^ (r i : ℕ)) *
      (∏ i, NumberField.Units.fundSystem F i ^ (e i / (m : ℤ))) ^ m by
    rw [hx, mul_assoc, ← Finset.prod_pow, ← Finset.prod_mul_distrib, hprod],
    inv_mul_cancel_left]

/-- Finiteness of `U⁺ ⧸ (U⁺ ∩ ((𝓞 F)ˣ)^m)` for every `m > 0`. -/
theorem finite_totallyPositiveIntegerUnits_quot_pow (F : Type*) [Field F] [NumberField F]
    {m : ℕ} (hm : 0 < m) :
    Finite (NumberField.totallyPositiveIntegerUnits (K := F) ⧸
      ((powMonoidHom m : (𝓞 F)ˣ →* (𝓞 F)ˣ).range).subgroupOf
        (NumberField.totallyPositiveIntegerUnits (K := F))) := by
  have := finite_units_quot_pow F hm
  let S := (powMonoidHom m : (𝓞 F)ˣ →* (𝓞 F)ˣ).range
  refine Finite.of_injective
    (QuotientGroup.lift (S.subgroupOf (NumberField.totallyPositiveIntegerUnits (K := F)))
      ((QuotientGroup.mk' S).comp (NumberField.totallyPositiveIntegerUnits (K := F)).subtype)
      fun _ hu ↦ (QuotientGroup.eq_one_iff _).mpr hu) fun a b h ↦ ?_
  induction a using QuotientGroup.induction_on with | H x =>
  induction b using QuotientGroup.induction_on with | H y =>
  have hmem : (x : (𝓞 F)ˣ)⁻¹ * (y : (𝓞 F)ˣ) ∈ S :=
    QuotientGroup.eq.mp (show (QuotientGroup.mk (x : (𝓞 F)ˣ) : (𝓞 F)ˣ ⧸ S) =
      QuotientGroup.mk (y : (𝓞 F)ˣ) from h)
  exact QuotientGroup.eq.mpr hmem

/-- If `w₀ ∈ (𝓞 F)ˣ` is positive at a real place `v₀` and not a square in `(𝓞 F)ˣ`, then `w₀` is
not a 4th power in `F(ζ)` for any primitive `2^(j+2)`-th root of unity `ζ ∈ New.Ω`. -/
theorem not_fourth_power_in_cyclotomic [NumberField.IsTotallyReal F] [Algebra F New.Ω]
    (v₀ : InfinitePlace F) {w₀ : (𝓞 F)ˣ} (hw₀_pos : 0 < realEmb v₀ ((w₀ : 𝓞 F) : F))
    (hw₀_nsq : w₀ ∉ (powMonoidHom 2 : (𝓞 F)ˣ →* (𝓞 F)ˣ).range)
    {j : ℕ} {ζ : New.Ω} (hζ : IsPrimitiveRoot ζ (2 ^ (j + 2)))
    (α : New.Ω) (hα : α ^ 4 = algebraMap F New.Ω ((w₀ : 𝓞 F) : F)) :
    α ∉ IntermediateField.adjoin F ({ζ} : Set New.Ω) := by
  intro hα_mem
  let E : IntermediateField F New.Ω := IntermediateField.adjoin F ({ζ} : Set New.Ω)
  have hζ_mem : ζ ∈ E := IntermediateField.subset_adjoin F {ζ} rfl
  have hζ_pow : ζ ^ (2 ^ (j + 2)) = 1 := hζ.pow_eq_one
  have hζ_inv : ζ⁻¹ ∈ E := E.inv_mem hζ_mem
  have hE_fin : FiniteDimensional F E := by
    have hint : IsIntegral F ζ :=
      ⟨Polynomial.X ^ (2 ^ (j + 2)) - 1,
        Polynomial.monic_X_pow_sub_C 1 (pow_ne_zero (j + 2) two_ne_zero), by simp [hζ_pow]⟩
    exact IntermediateField.adjoin.finiteDimensional hint
  -- Embed `E →+* ℂ` extending `realEmb v₀ : F →+* ℝ ↪ ℂ`.
  let ιF : F →+* ℂ := Complex.ofRealHom.comp (realEmb v₀)
  let : Algebra F ℂ := ιF.toAlgebra
  have hE_alg : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.of_finite F E
  let ιE : E →ₐ[F] ℂ := IsAlgClosed.lift
  -- Complex conjugation preserves `E` (it sends `ζ ↦ ζ⁻¹` and fixes `F`).
  have hζ_norm : ‖ιE ⟨ζ, hζ_mem⟩‖ = 1 := by
    have hp : ‖ιE ⟨ζ, hζ_mem⟩‖ ^ (2 ^ (j + 2)) = 1 := by
      rw [← norm_pow, ← map_pow]
      have h1 : (⟨ζ, hζ_mem⟩ : E) ^ (2 ^ (j + 2)) = 1 := Subtype.ext hζ_pow
      rw [h1, map_one, norm_one]
    have hnn : 0 ≤ ‖ιE ⟨ζ, hζ_mem⟩‖ := norm_nonneg _
    exact (pow_left_inj₀ hnn zero_le_one (pow_ne_zero (j + 2) two_ne_zero)).mp (by simpa using hp)
  have hconj_ζ : star (ιE ⟨ζ, hζ_mem⟩) = ιE ⟨ζ⁻¹, hζ_inv⟩ := by
    have hmul : ιE ⟨ζ, hζ_mem⟩ * star (ιE ⟨ζ, hζ_mem⟩) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        hζ_norm, one_pow, Complex.ofReal_one]
    have hmul2 : ιE ⟨ζ, hζ_mem⟩ * ιE ⟨ζ⁻¹, hζ_inv⟩ = 1 := by
      rw [← map_mul]
      exact (congrArg ιE (Subtype.ext (mul_inv_cancel₀ (hζ.ne_zero (pow_ne_zero _ two_ne_zero))))).trans
        (map_one ιE)
    exact mul_left_cancel₀ (fun h0 ↦ by rw [h0, zero_mul] at hmul; exact zero_ne_one hmul)
      (hmul.trans hmul2.symm)
  -- Build the `F`-algebra automorphism `c : E ≃ₐ[F] E` realizing complex conjugation on `ιE`.
  have hconj_mem (x : E) : ∃ y : E, ιE y = star (ιE x) := by
    rcases x with ⟨x, hx_mem⟩
    induction hx_mem using IntermediateField.adjoin_induction with
    | mem y hy =>
      have hyz : y = ζ := Set.mem_singleton_iff.mp hy
      subst y
      exact ⟨⟨ζ⁻¹, hζ_inv⟩, hconj_ζ.symm⟩
    | algebraMap a =>
      refine ⟨algebraMap F E a, ?_⟩
      change ιE (algebraMap F E a) = star (ιE (algebraMap F E a))
      rw [AlgHom.commutes]
      change Complex.ofReal (realEmb v₀ a) = star (Complex.ofReal (realEmb v₀ a))
      simp
    | add x₁ x₂ h₁ h₂ ih₁ ih₂ =>
      obtain ⟨y₁, hy₁⟩ := ih₁; obtain ⟨y₂, hy₂⟩ := ih₂
      refine ⟨y₁ + y₂, ?_⟩
      rw [map_add, hy₁, hy₂, ← star_add, ← map_add]; rfl
    | mul x₁ x₂ h₁ h₂ ih₁ ih₂ =>
      obtain ⟨y₁, hy₁⟩ := ih₁; obtain ⟨y₂, hy₂⟩ := ih₂
      refine ⟨y₁ * y₂, ?_⟩
      rw [map_mul, hy₁, hy₂, ← star_mul, mul_comm, ← map_mul]; rfl
    | inv x₁ h₁ ih₁ =>
      obtain ⟨y₁, hy₁⟩ := ih₁
      refine ⟨y₁⁻¹, ?_⟩
      rw [map_inv₀, hy₁, ← star_inv₀, ← map_inv₀]; rfl
  choose cFun hcFun using hconj_mem
  have hc_inj : Function.Injective cFun := fun x y hxy ↦
    ιE.injective (star_injective ((hcFun x).symm.trans ((congrArg ιE hxy).trans (hcFun y))))
  let cHom : E →ₐ[F] E :=
    { toFun := cFun
      map_one' := ιE.injective (show ιE (cFun 1) = ιE 1 by rw [hcFun 1, map_one, star_one])
      map_mul' := fun x y ↦ ιE.injective (show ιE (cFun (x * y)) = ιE (cFun x * cFun y) by
        rw [hcFun, map_mul, map_mul, hcFun, hcFun, star_mul, mul_comm])
      map_zero' := ιE.injective (show ιE (cFun 0) = ιE 0 by rw [hcFun 0, map_zero, star_zero])
      map_add' := fun x y ↦ ιE.injective (show ιE (cFun (x + y)) = ιE (cFun x + cFun y) by
        rw [hcFun, map_add, map_add, hcFun, hcFun, star_add])
      commutes' := fun a ↦ ιE.injective (show ιE (cFun (algebraMap F E a)) = ιE (algebraMap F E a) by
        rw [hcFun, AlgHom.commutes]
        change star (Complex.ofReal (realEmb v₀ a)) = Complex.ofReal (realEmb v₀ a)
        simp) }
  let c : E ≃ₐ[F] E := AlgEquiv.ofBijective cHom
    ⟨hc_inj, (LinearMap.injective_iff_surjective (f := cHom.toLinearMap)).mp hc_inj⟩
  -- `E / F` is abelian Galois: every `σ : E ≃ₐ[F] E` maps `ζ ↦ ζ ^ k`, so `c` commutes with `σ`.
  have hE_split : Polynomial.IsSplittingField F E (Polynomial.X ^ (2 ^ (j + 2)) - 1) := by
    refine ⟨?_, ?_⟩
    · have hζE : IsPrimitiveRoot (⟨ζ, hζ_mem⟩ : E) (2 ^ (j + 2)) :=
        IsPrimitiveRoot.of_map_of_injective (f := E.val.toRingHom) hζ Subtype.val_injective
      have hmap : Polynomial.map (algebraMap F E) (Polynomial.X ^ (2 ^ (j + 2)) - 1) =
          Polynomial.X ^ (2 ^ (j + 2)) - 1 := by simp
      rw [hmap]
      have hprod : (Polynomial.X ^ (2 ^ (j + 2)) - 1 : Polynomial E) =
          ∏ k ∈ Finset.range (2 ^ (j + 2)), (Polynomial.X - Polynomial.C ((⟨ζ, hζ_mem⟩ : E) ^ k)) := by
        have hdvd : (∏ k ∈ Finset.range (2 ^ (j + 2)),
            (Polynomial.X - Polynomial.C ((⟨ζ, hζ_mem⟩ : E) ^ k))) ∣
            (Polynomial.X ^ (2 ^ (j + 2)) - 1 : Polynomial E) := by
          refine Finset.prod_dvd_of_coprime ?_ fun k _ ↦ ?_
          · intro a ha b hb hab
            refine Polynomial.isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 _ (sub_ne_zero.mpr fun heq ↦ hab ?_))
            exact hζE.injOn_pow ha hb heq
          · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
            simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
            rw [← pow_mul, mul_comm, pow_mul,
              show (⟨ζ, hζ_mem⟩ : E) ^ (2 ^ (j + 2)) = 1 from Subtype.ext hζ_pow, one_pow, sub_self]
        have hmon1 : (Polynomial.X ^ (2 ^ (j + 2)) - 1 : Polynomial E).Monic :=
          Polynomial.monic_X_pow_sub_C 1 (pow_ne_zero (j + 2) two_ne_zero)
        have hmon2 : (∏ k ∈ Finset.range (2 ^ (j + 2)),
            (Polynomial.X - Polynomial.C ((⟨ζ, hζ_mem⟩ : E) ^ k))).Monic :=
          Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
        have hdeg1 : (Polynomial.X ^ (2 ^ (j + 2)) - 1 : Polynomial E).natDegree = 2 ^ (j + 2) := by
          simpa using Polynomial.natDegree_X_pow_sub_C (n := 2 ^ (j + 2)) (a := (1 : E))
        have hdeg2 : (∏ k ∈ Finset.range (2 ^ (j + 2)),
            (Polynomial.X - Polynomial.C ((⟨ζ, hζ_mem⟩ : E) ^ k))).natDegree = 2 ^ (j + 2) := by
          rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
          simp
        exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmon2 hmon1 hdvd (by omega)
      rw [hprod]
      exact Polynomial.Splits.prod fun _ _ ↦ Polynomial.Splits.X_sub_C _
    · rw [eq_top_iff]
      intro x hx_top
      clear hx_top
      rcases x with ⟨x, hx⟩
      induction hx using IntermediateField.adjoin_induction with
      | mem y hy =>
        have hyz : y = ζ := Set.mem_singleton_iff.mp hy; subst y
        refine Algebra.subset_adjoin ?_
        rw [Polynomial.mem_rootSet_of_ne]
        · simp only [Polynomial.aeval_sub, Polynomial.aeval_X_pow, map_one]
          rw [show (⟨ζ, hζ_mem⟩ : E) ^ (2 ^ (j + 2)) = 1 from Subtype.ext hζ_pow, sub_self]
        · exact (Polynomial.monic_X_pow_sub_C (1 : F) (pow_ne_zero (j + 2) two_ne_zero)).ne_zero
      | algebraMap a => exact Subalgebra.algebraMap_mem _ a
      | add _ _ _ _ ih₁ ih₂ => exact Subalgebra.add_mem _ ih₁ ih₂
      | mul _ _ _ _ ih₁ ih₂ => exact Subalgebra.mul_mem _ ih₁ ih₂
      | inv y hy ih =>
        by_cases hy0 : (⟨y, hy⟩ : E) = 0
        · rw [show (⟨y⁻¹, E.inv_mem hy⟩ : E) = (⟨y, hy⟩ : E)⁻¹ from rfl, hy0, inv_zero]
          exact Subalgebra.zero_mem _
        · let A := Algebra.adjoin F (Polynomial.rootSet
            (Polynomial.X ^ (2 ^ (j + 2)) - 1 : Polynomial F) E : Set E)
          have : Module.Finite F A :=
            Module.Finite.of_injective A.val.toLinearMap Subtype.val_injective
          let z : A := ⟨⟨y, hy⟩, ih⟩
          have hz_inj : Function.Injective (LinearMap.mulLeft F z) := fun a b hab ↦
            Subtype.ext (mul_left_cancel₀ hy0 (congrArg Subtype.val hab))
          obtain ⟨w, hw⟩ :=
            (LinearMap.injective_iff_surjective (f := LinearMap.mulLeft F z)).mp hz_inj 1
          have hw_eq : w.1 = (⟨y, hy⟩ : E)⁻¹ :=
            mul_left_cancel₀ hy0 ((congrArg Subtype.val hw).trans (mul_inv_cancel₀ hy0).symm)
          exact show (⟨y, hy⟩ : E)⁻¹ ∈ A from hw_eq ▸ w.2
  have hE_norm : Normal F E := Normal.of_isSplittingField (Polynomial.X ^ (2 ^ (j + 2)) - 1)
  have hE_gal : IsGalois F E := ⟨⟩
  -- Every `σ : E ≃ₐ[F] E` commutes with `c`.
  have hcomm (σ : E ≃ₐ[F] E) : c.trans σ = σ.trans c := by
    have hζE : IsPrimitiveRoot (⟨ζ, hζ_mem⟩ : E) (2 ^ (j + 2)) :=
      IsPrimitiveRoot.of_map_of_injective (f := E.val.toRingHom) hζ Subtype.val_injective
    have hpow_σ : σ ⟨ζ, hζ_mem⟩ ^ (2 ^ (j + 2)) = 1 := by
      rw [← map_pow, show (⟨ζ, hζ_mem⟩ : E) ^ (2 ^ (j + 2)) = 1 from Subtype.ext hζ_pow, map_one]
    obtain ⟨k, -, hk⟩ := hζE.eq_pow_of_pow_eq_one hpow_σ
    have hcz : c ⟨ζ, hζ_mem⟩ = ⟨ζ, hζ_mem⟩⁻¹ :=
      ιE.injective ((hcFun ⟨ζ, hζ_mem⟩).trans hconj_ζ)
    have hgen : (c.trans σ) ⟨ζ, hζ_mem⟩ = (σ.trans c) ⟨ζ, hζ_mem⟩ := by
      simp only [AlgEquiv.trans_apply, hcz, map_inv₀, ← hk, map_pow, inv_pow]
    ext ⟨x, hx⟩
    induction hx using IntermediateField.adjoin_induction with
    | mem y hy =>
      have hyz : y = ζ := Set.mem_singleton_iff.mp hy; subst y
      exact congrArg Subtype.val hgen
    | algebraMap a =>
      change (c.trans σ (algebraMap F E a)).1 = (σ.trans c (algebraMap F E a)).1
      rw [AlgEquiv.commutes, AlgEquiv.commutes]
    | add x₁ x₂ h₁ h₂ ih₁ ih₂ =>
      change (c.trans σ (⟨x₁, h₁⟩ + ⟨x₂, h₂⟩)).1 = (σ.trans c (⟨x₁, h₁⟩ + ⟨x₂, h₂⟩)).1
      simp only [map_add, IntermediateField.coe_add, ih₁, ih₂]
    | mul x₁ x₂ h₁ h₂ ih₁ ih₂ =>
      change (c.trans σ (⟨x₁, h₁⟩ * ⟨x₂, h₂⟩)).1 = (σ.trans c (⟨x₁, h₁⟩ * ⟨x₂, h₂⟩)).1
      simp only [map_mul, IntermediateField.coe_mul, ih₁, ih₂]
    | inv x₁ h₁ ih =>
      change (c.trans σ (⟨x₁, h₁⟩⁻¹)).1 = (σ.trans c (⟨x₁, h₁⟩⁻¹)).1
      simp only [map_inv₀, IntermediateField.coe_inv, ih]
  -- `α² ∉ F` since `w₀` is not a square in `(𝓞 F)ˣ`.
  let αE : E := ⟨α, hα_mem⟩
  have hαE4 : αE ^ 4 = algebraMap F E ((w₀ : 𝓞 F) : F) := Subtype.ext hα
  have hαE_ne : αE ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (by decide)] at hαE4
    exact ((map_ne_zero_iff (algebraMap F E) (algebraMap F E).injective).mpr
      ((map_ne_zero_iff (algebraMap (𝓞 F) F)
        (IsFractionRing.injective (𝓞 F) F)).mpr w₀.ne_zero)) hαE4.symm
  have hα2_nmem : αE ^ 2 ∉ Set.range (algebraMap F E) := by
    rintro ⟨a, ha⟩
    have ha2 : a ^ 2 = ((w₀ : 𝓞 F) : F) := (algebraMap F E).injective <| by
      rw [map_pow, ha, ← pow_mul, hαE4]
    have ha_int : IsIntegral (𝓞 F) a :=
      ⟨Polynomial.X ^ 2 - Polynomial.C (w₀ : 𝓞 F),
        Polynomial.monic_X_pow_sub_C _ two_ne_zero, by simp [ha2]⟩
    obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp ha_int
    have hb2 : b ^ 2 = (w₀ : 𝓞 F) := IsFractionRing.injective (𝓞 F) F (by rw [map_pow, hb, ha2])
    have hb_unit : IsUnit b := isUnit_iff_exists_inv.mpr ⟨b * (w₀⁻¹ : (𝓞 F)ˣ), by
      rw [← mul_assoc, ← sq, hb2, Units.mul_inv]⟩
    exact hw₀_nsq ⟨hb_unit.unit, Units.ext (by simpa [powMonoidHom] using hb2)⟩
  -- Pick `σ : E ≃ₐ[F] E` moving `αE²`; then `σ αE = ±iE * αE` while `c αE = ±αE`, `c iE = -iE`.
  obtain ⟨σ, hσ_ne⟩ : ∃ σ : E ≃ₐ[F] E, σ (αE ^ 2) ≠ αE ^ 2 := by
    by_contra! hall
    have hmem : αE ^ 2 ∈ IntermediateField.fixedField (⊤ : Subgroup (E ≃ₐ[F] E)) :=
      (IntermediateField.mem_fixedField_iff (⊤ : Subgroup (E ≃ₐ[F] E)) (αE ^ 2)).mpr
        (fun σ _ ↦ hall σ)
    rw [InfiniteGalois.fixedField_bot] at hmem
    exact hα2_nmem hmem
  have hσ_sq : σ (αE ^ 2) = -(αE ^ 2) := by
    have h1 : σ (αE ^ 2) ^ 2 = (αE ^ 2) ^ 2 := by
      rw [← map_pow, ← pow_mul, show 2 * 2 = 4 from rfl, hαE4, AlgEquiv.commutes]
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp h1).resolve_left hσ_ne
  let iE : E := ⟨ζ, hζ_mem⟩ ^ (2 ^ j)
  have hiE_prim : IsPrimitiveRoot iE 4 := by
    have hζE : IsPrimitiveRoot (⟨ζ, hζ_mem⟩ : E) (2 ^ (j + 2)) :=
      IsPrimitiveRoot.of_map_of_injective (f := E.val.toRingHom) hζ Subtype.val_injective
    have hpow : 2 ^ (j + 2) = 2 ^ j * 4 := by rw [pow_add]; ring
    rw [hpow] at hζE
    exact hζE.pow (by positivity) (by simp)
  have hiE_sq : iE ^ 2 = -1 := by
    have h4 : iE ^ 4 = 1 := hiE_prim.pow_eq_one
    have h2 : iE ^ 2 ≠ 1 := fun h1 ↦ by
      have hd := hiE_prim.dvd_of_pow_eq_one 2 h1; omega
    exact (sq_eq_one_iff.mp (by rw [← pow_mul]; exact h4)).resolve_left h2
  have hc_iE : c iE = -iE := by
    have hcz : c ⟨ζ, hζ_mem⟩ = ⟨ζ, hζ_mem⟩⁻¹ :=
      ιE.injective ((hcFun ⟨ζ, hζ_mem⟩).trans hconj_ζ)
    have hci : c iE = iE⁻¹ := by dsimp only [iE]; rw [map_pow, hcz, inv_pow]
    rw [hci]; apply inv_eq_of_mul_eq_one_left; linear_combination -hiE_sq
  have hσ_α : σ αE = iE * αE ∨ σ αE = -(iE * αE) := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← map_pow, hσ_sq, mul_pow, hiE_sq]; ring
  have hc_α : c αE = αE ∨ c αE = -αE := by
    have h4 : ιE αE ^ 4 = Complex.ofReal (realEmb v₀ ((w₀ : 𝓞 F) : F)) := by
      rw [← map_pow, hαE4, AlgHom.commutes]; rfl
    have hsq_real : (ιE αE ^ 2).im = 0 := by
      let z : ℂ := ιE αE ^ 2
      have h1 : z ^ 2 = Complex.ofReal (realEmb v₀ ((w₀ : 𝓞 F) : F)) := by
        dsimp only [z]; rw [← pow_mul]; exact h4
      have hre : z.re ^ 2 - z.im ^ 2 = realEmb v₀ ((w₀ : 𝓞 F) : F) := by
        have := congrArg Complex.re h1
        simpa [sq, Complex.mul_re] using this
      have him : 2 * z.re * z.im = 0 := by
        have := congrArg Complex.im h1
        simp only [sq, Complex.mul_im, Complex.ofReal_im] at this
        linarith
      rcases mul_eq_zero.mp him with hre0 | him0
      · have hre0' : z.re = 0 := (mul_eq_zero.mp hre0).resolve_left two_ne_zero
        rw [hre0', zero_pow two_ne_zero, zero_sub] at hre
        nlinarith [sq_nonneg z.im, hw₀_pos]
      · exact him0
    have hc_sq : c (αE ^ 2) = αE ^ 2 := ιE.injective <| show ιE (c (αE ^ 2)) = ιE (αE ^ 2) by
      change ιE (cFun (αE ^ 2)) = ιE (αE ^ 2)
      rw [hcFun, Complex.star_def, Complex.conj_eq_iff_im, map_pow]; exact hsq_real
    rw [map_pow] at hc_sq
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hc_sq
  have hcs : c (σ αE) = σ (c αE) := congrArg (fun f : E ≃ₐ[F] E ↦ f αE) (hcomm σ).symm
  have hiα_ne : iE * αE ≠ 0 := mul_ne_zero (hiE_prim.ne_zero (by decide)) hαE_ne
  rcases hσ_α with hσ1 | hσ1 <;> rcases hc_α with hc1 | hc1
  · rw [hσ1, hc1, map_mul, hc_iE, hc1, hσ1] at hcs
    exact (mul_ne_zero (two_ne_zero : (2 : E) ≠ 0) hiα_ne) (by linear_combination -hcs)
  · rw [hσ1, hc1, map_mul, hc_iE, hc1, map_neg, hσ1] at hcs
    exact (mul_ne_zero (two_ne_zero : (2 : E) ≠ 0) hiα_ne) (by linear_combination hcs)
  · rw [hσ1, hc1, map_neg, map_mul, hc_iE, hc1, hσ1] at hcs
    exact (mul_ne_zero (two_ne_zero : (2 : E) ≠ 0) hiα_ne) (by linear_combination hcs)
  · rw [hσ1, hc1, map_neg, map_mul, hc_iE, hc1, map_neg, hσ1] at hcs
    exact (mul_ne_zero (two_ne_zero : (2 : E) ≠ 0) hiα_ne) (by linear_combination -hcs)

end ChevalleyUnitAux

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
