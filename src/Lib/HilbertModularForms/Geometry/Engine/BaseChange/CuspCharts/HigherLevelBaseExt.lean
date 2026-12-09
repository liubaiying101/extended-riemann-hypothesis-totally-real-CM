module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.LocalCompletionComparison
public import Lib.HilbertModularForms.Geometry.Engine.RMCuspChartIso
public import TauCeti.RingTheory.AdicCompletion.LocalRing
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.AdicCompletion.DiscreteValuationRing

/-!
# Higher-Level Prime-to-`p` Cyclotomic Base Extension (`M2b`)

Extends `(N₀, D₀, p, ιO₀, S₀)` to `O_big := CycAway (M_big * N₀) (M_big * D₀)` for any
`M_big ≠ 0` with `p ∤ M_big`: injective `i_O`, complex embedding `ιO_big` extending `ιO₀`,
lying-over `S_big`, local injective `i_loc`, injective integral `i_unr`, finite fiber
`O_big ⧸ S₀.𝔭.map i_O`, and root-of-unity lift `exists_zeta_in_big`.
-/

@[expose] public section

noncomputable section

open IsLocalRing NumberField
open TauCeti.GlobalNumberFields Lib.HilbertModularForms.Geometry.DelignePappas
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.Engine.BaseChange
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts

section HigherLevelBase

private lemma ringHom_eq_of_isHausdorff_padicInt' {p : ℕ} [Fact p.Prime] {A : Type*}
    [CommRing A] (I : Ideal A) (hp : (p : A) ∈ I) [IsHausdorff I A] (f g : ℤ_[p] →+* A) : f = g := by
  ext z; refine (IsHausdorff.eq_iff_smodEq (I := I)).mpr fun n ↦ ?_; rw [SModEq.sub_mem]
  let r : ℤ := (PadicInt.toZModPow n z).cast
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (show z - (r : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ n} by
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_intCast, ZMod.intCast_cast, ZMod.cast_id, sub_self])
  have hsub : f z - g z = (p : A) ^ n * (f w - g w) := by
    rw [eq_add_of_sub_eq' hw, map_add, map_add, map_intCast, map_intCast, map_mul, map_mul,
      map_pow, map_pow, map_natCast, map_natCast]; ring
  rw [hsub]; exact Submodule.smul_mem_smul (Ideal.pow_mem_pow hp n) trivial

private lemma isIntegral_of_padicInt_finite {p : ℕ} [Fact p.Prime] {A B : Type}
    [CommRing A] [CommRing B] [Algebra ℤ_[p] A] [Algebra ℤ_[p] B] [Module.Finite ℤ_[p] B]
    (f : A →+* B) (hcomm : f.comp (algebraMap ℤ_[p] A) = algebraMap ℤ_[p] B) : f.IsIntegral := by
  let _ : Algebra A B := f.toAlgebra
  have _ : IsScalarTower ℤ_[p] A B := .of_algebraMap_eq fun z ↦ (RingHom.congr_fun hcomm z).symm
  have _ : Module.Finite A B := Module.Finite.of_restrictScalars_finite ℤ_[p] A B
  have _ : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  exact fun x ↦ Algebra.IsIntegral.isIntegral (R := A) x

private lemma cyclotomicField_emb {N₀ M_big : ℕ} [NeZero N₀] [NeZero M_big] :
    Nonempty (CyclotomicField N₀ ℚ →ₐ[ℚ] CyclotomicField (M_big * N₀) ℚ) := by
  let K₀ := CyclotomicField N₀ ℚ; let K₁ := CyclotomicField (M_big * N₀) ℚ
  have hMN : M_big * N₀ ≠ 0 := mul_ne_zero (NeZero.ne M_big) (NeZero.ne N₀)
  let _ : NeZero (M_big * N₀) := ⟨hMN⟩
  let _ : IsCyclotomicExtension {N₀} ℚ K₀ := CyclotomicField.isCyclotomicExtension N₀ ℚ
  let _ : IsCyclotomicExtension {M_big * N₀} ℚ K₁ := CyclotomicField.isCyclotomicExtension (M_big * N₀) ℚ
  obtain ⟨ζ₁, hζ₁⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot ℚ K₁ (Set.mem_singleton (M_big * N₀)) hMN
  have hζ₀ : IsPrimitiveRoot (ζ₁ ^ M_big) N₀ :=
    hζ₁.pow (mul_pos (Nat.pos_of_ne_zero (NeZero.ne M_big)) (Nat.pos_of_ne_zero (NeZero.ne N₀))) rfl
  let E : IntermediateField ℚ K₁ := IntermediateField.adjoin ℚ {ζ₁ ^ M_big}
  let _ : IsCyclotomicExtension {N₀} ℚ E :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin N₀ ℚ K₁ E hζ₀).mpr rfl
  exact ⟨E.val.comp (IsCyclotomicExtension.algEquiv {N₀} ℚ K₀ E).toAlgHom⟩

private lemma exists_ringOfIntegers_hom {K₀ K₁ : Type} [Field K₀] [Field K₁]
    [NumberField K₀] [NumberField K₁] (jK : K₀ →ₐ[ℚ] K₁) :
    ∃ jO : 𝓞 K₀ →+* 𝓞 K₁, (∀ x : 𝓞 K₀, ((jO x : 𝓞 K₁) : K₁) = jK (x : K₀)) ∧
      Function.Injective jO ∧ jO.IsIntegral := by
  let jO : 𝓞 K₀ →+* 𝓞 K₁ :=
    { toFun x := ⟨jK (x : K₀), IsIntegral.map jK x.2⟩
      map_one' := Subtype.ext (map_one jK), map_zero' := Subtype.ext (map_zero jK)
      map_add' _ _ := Subtype.ext (map_add jK _ _), map_mul' _ _ := Subtype.ext (map_mul jK _ _) }
  refine ⟨jO, fun _ ↦ rfl, fun _ _ h ↦ Subtype.ext (jK.injective (congrArg Subtype.val h)), ?_⟩
  let _ : Algebra (𝓞 K₀) (𝓞 K₁) := jO.toAlgebra
  have hZ : Algebra.IsIntegral ℤ (𝓞 K₁) := inferInstance
  exact fun y ↦ IsIntegral.tower_top (R := ℤ) (A := 𝓞 K₀) (B := 𝓞 K₁) (hZ.isIntegral y)

private lemma irreducible_of_span_maximalIdeal {A : Type} [CommRing A] [IsDomain A] [IsLocalRing A]
    {π : A} (hπ_ne : π ≠ 0) (hspan : maximalIdeal A = Ideal.span {π}) : Irreducible π := by
  refine ⟨fun hu ↦ (maximalIdeal.isMaximal A).ne_top
    (Ideal.eq_top_of_isUnit_mem _ (hspan ▸ Ideal.subset_span rfl) hu), fun a b hab ↦ ?_⟩
  have hmem : a * b ∈ maximalIdeal A := hab ▸ hspan ▸ Ideal.subset_span rfl
  rcases (maximalIdeal.isMaximal A).isPrime.mem_or_mem hmem with ha | hb
  · rw [hspan, Ideal.mem_span_singleton] at ha; obtain ⟨c, rfl⟩ := ha
    exact Or.inr (IsUnit.of_mul_eq_one_right c (mul_left_cancel₀ hπ_ne (by rw [mul_one, ← mul_assoc]; exact hab)).symm)
  · rw [hspan, Ideal.mem_span_singleton] at hb; obtain ⟨c, rfl⟩ := hb
    exact Or.inl (IsUnit.of_mul_eq_one c (mul_left_cancel₀ hπ_ne (by rw [mul_one]; linear_combination hab)).symm)

private lemma injective_adicCompletion_of_dvr
    {R S : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    (f : R →+* S) (hf_inj : Function.Injective f) (hle : (maximalIdeal R).map f ≤ maximalIdeal S) :
    Function.Injective (adicCompletionLiftQuotHom (maximalIdeal R) (maximalIdeal S) f hle) := by
  let Rhat := AdicCompletion (maximalIdeal R) R
  let fhat := adicCompletionLiftQuotHom (maximalIdeal R) (maximalIdeal S) f hle
  have hof (r : R) : fhat (AdicCompletion.of (maximalIdeal R) R r) = AdicCompletion.of (maximalIdeal S) S (f r) := by
    ext n; exact adicCompletionLiftQuotHom_val _ _ f hle (AdicCompletion.of _ R r) n r rfl
  let ϖ : R := Submodule.IsPrincipal.generator (maximalIdeal R)
  have hϖ_gen : maximalIdeal R = Ideal.span {ϖ} := (Submodule.IsPrincipal.span_singleton_generator (maximalIdeal R)).symm
  have hϖ_ne : ϖ ≠ 0 := fun h0 ↦ IsDiscreteValuationRing.not_a_field R (by rw [hϖ_gen, h0, Ideal.span_singleton_zero])
  have hϖhat_ne : AdicCompletion.of (maximalIdeal R) R ϖ ≠ 0 := fun h0 ↦
    hϖ_ne (AdicCompletion.of_injective (maximalIdeal R) R (h0.trans (map_zero (AdicCompletion.of (maximalIdeal R) R)).symm))
  have hϖhat_gen : maximalIdeal Rhat = Ideal.span {AdicCompletion.of (maximalIdeal R) R ϖ} := by
    have h2 : Ideal.map (algebraMap R Rhat) (maximalIdeal R) = Ideal.map (algebraMap R Rhat) (Ideal.span {ϖ}) :=
      congrArg (Ideal.map (algebraMap R Rhat)) hϖ_gen
    rw [Ideal.map_span, Set.image_singleton] at h2; exact (AdicCompletion.maximalIdeal_eq_map (R := R)).trans h2
  rw [injective_iff_map_eq_zero]; intro x hx; by_contra hx0
  obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0
    (irreducible_of_span_maximalIdeal hϖhat_ne hϖhat_gen)
  rw [map_mul, map_pow, hof] at hx
  have hfϖ_ne : AdicCompletion.of (maximalIdeal S) S (f ϖ) ≠ 0 := fun h0 ↦
    hϖ_ne (hf_inj ((AdicCompletion.of_injective (maximalIdeal S) S
      (h0.trans (map_zero (AdicCompletion.of (maximalIdeal S) S)).symm)).trans (map_zero f).symm))
  exact mul_ne_zero (u.isUnit.map fhat).ne_zero (pow_ne_zero k hfϖ_ne) hx

/-- Packaged prime-to-`p` higher-level cyclotomic base extension `O_glob → O_big`. -/
structure HigherLevelBaseData (N₀ D₀ M_big p : ℕ) [NeZero N₀] [NeZero D₀] [NeZero M_big]
    [Fact p.Prime] {hpD₀ : ¬ p ∣ D₀} (ιO₀ : CycAway N₀ D₀ →+* ℂ)
    (S₀ : LocalCompletionSetup N₀ D₀ p hpD₀) : Type where
  hp_big : ¬ p ∣ M_big * D₀
  i_O : CycAway N₀ D₀ →+* CycAway (M_big * N₀) (M_big * D₀)
  hi_O_inj : Function.Injective i_O
  ιO_big : CycAway (M_big * N₀) (M_big * D₀) →+* ℂ
  hιO_big_inj : Function.Injective ιO_big
  hιO_comp : ιO_big.comp i_O = ιO₀
  S_big : LocalCompletionSetup (M_big * N₀) (M_big * D₀) p hp_big
  h𝔭_over : S_big.𝔭.comap i_O = S₀.𝔭
  i_loc : S₀.RLoc →+* S_big.RLoc
  [instLocal_loc : IsLocalHom i_loc]
  hi_loc_inj : Function.Injective i_loc
  hi_loc_comp : i_loc.comp (algebraMap (CycAway N₀ D₀) S₀.RLoc) =
    (algebraMap (CycAway (M_big * N₀) (M_big * D₀)) S_big.RLoc).comp i_O
  i_unr : S₀.OUnr →+* S_big.OUnr
  hi_unr_inj : Function.Injective i_unr
  hi_unr_int : i_unr.IsIntegral
  hi_unr_comp : i_unr.comp S₀.toUnr = S_big.toUnr.comp i_O
  hO_big_quot_fin :
    let _ : Algebra (CycAway N₀ D₀) (CycAway (M_big * N₀) (M_big * D₀)) := i_O.toAlgebra
    Module.Finite (CycAway N₀ D₀) (CycAway (M_big * N₀) (M_big * D₀) ⧸ S₀.𝔭.map i_O)
  exists_zeta_in_big : ∀ {M : ℕ}, M ∣ M_big * N₀ → ∀ (z : ℂ), z ^ M = 1 →
    ∃ ζ : (CycAway (M_big * N₀) (M_big * D₀))ˣ, ιO_big ζ = z

attribute [instance] HigherLevelBaseData.instLocal_loc

/-- Unconditional existence of `HigherLevelBaseData` for any `M_big ≠ 0` with `p ∤ M_big`. -/
theorem exists_higherLevelBaseData (N₀ D₀ M_big p : ℕ) [NeZero N₀] [NeZero D₀] [NeZero M_big]
    [Fact p.Prime] {hpD₀ : ¬ p ∣ D₀} (ιO₀ : CycAway N₀ D₀ →+* ℂ)
    (hιO₀ : Function.Injective ιO₀) (S₀ : LocalCompletionSetup N₀ D₀ p hpD₀)
    (hpM : ¬ p ∣ M_big) :
    Nonempty (HigherLevelBaseData N₀ D₀ M_big p ιO₀ S₀) := by
  have hp_prime : p.Prime := Fact.out
  have hp_big : ¬ p ∣ M_big * D₀ := fun h ↦ (hp_prime.dvd_mul.mp h).elim hpM hpD₀
  have hMN : M_big * N₀ ≠ 0 := mul_ne_zero (NeZero.ne M_big) (NeZero.ne N₀)
  have hMD : M_big * D₀ ≠ 0 := mul_ne_zero (NeZero.ne M_big) (NeZero.ne D₀)
  let _ : NeZero (M_big * N₀) := ⟨hMN⟩
  let _ : NeZero (M_big * D₀) := ⟨hMD⟩
  let K₀ := CyclotomicField N₀ ℚ
  let K₁ := CyclotomicField (M_big * N₀) ℚ
  let O₀ := CycAway N₀ D₀
  let O₁ := CycAway (M_big * N₀) (M_big * D₀)
  let _ : IsDomain O₀ := isDomain_cycAway N₀ D₀
  let _ : IsDomain O₁ := isDomain_cycAway (M_big * N₀) (M_big * D₀)
  let _ : IsDedekindDomain O₀ := isDedekindDomain_cycAway N₀ D₀
  let _ : IsDedekindDomain O₁ := isDedekindDomain_cycAway (M_big * N₀) (M_big * D₀)
  obtain ⟨jK⟩ := cyclotomicField_emb (N₀ := N₀) (M_big := M_big)
  obtain ⟨jO, hjO_val, hjO_inj, hjO_int⟩ := exists_ringOfIntegers_hom jK
  have hD₀_unit : IsUnit (algebraMap (𝓞 K₁) O₁ (jO (D₀ : 𝓞 K₀))) := by
    rw [show algebraMap (𝓞 K₁) O₁ (jO (D₀ : 𝓞 K₀)) = (D₀ : O₁) by simp]
    exact isUnit_natCast_cycAway_of_dvd (M_big * N₀) (M_big * D₀) D₀ (dvd_mul_left D₀ M_big)
  let i_O : O₀ →+* O₁ :=
    IsLocalization.Away.lift (D₀ : 𝓞 K₀) (g := (algebraMap (𝓞 K₁) O₁).comp jO) hD₀_unit
  have hi_O_alg (a : 𝓞 K₀) : i_O (algebraMap (𝓞 K₀) O₀ a) = algebraMap (𝓞 K₁) O₁ (jO a) :=
    IsLocalization.Away.lift_eq (D₀ : 𝓞 K₀) hD₀_unit a
  have haway_compat (x : O₀) : awayLift (M_big * D₀) hMD (i_O x) = jK (awayLift D₀ (NeZero.ne D₀) x) := by
    obtain ⟨k, a, hxa⟩ := IsLocalization.Away.surj (D₀ : 𝓞 K₀) x
    apply mul_right_cancel₀ (pow_ne_zero k (Nat.cast_ne_zero.mpr (NeZero.ne D₀) : (D₀ : K₁) ≠ 0))
    calc awayLift (M_big * D₀) hMD (i_O x) * (D₀ : K₁) ^ k
        = awayLift (M_big * D₀) hMD (i_O (x * (algebraMap (𝓞 K₀) O₀ (D₀ : 𝓞 K₀)) ^ k)) := by
            rw [map_mul, map_pow, map_mul, map_pow, hi_O_alg, map_natCast,
              awayLift_algebraMap (m := M_big * N₀) (M_big * D₀) hMD]; simp
      _ = jK (a : K₀) := by rw [hxa, hi_O_alg, awayLift_algebraMap, hjO_val]
      _ = jK (awayLift D₀ (NeZero.ne D₀) (x * (algebraMap (𝓞 K₀) O₀ (D₀ : 𝓞 K₀)) ^ k)) := by
            rw [hxa, awayLift_algebraMap]
      _ = jK (awayLift D₀ (NeZero.ne D₀) x) * (D₀ : K₁) ^ k := by
            rw [map_mul, map_pow, awayLift_algebraMap, map_mul, map_pow]; simp
  have hi_O_inj : Function.Injective i_O := fun x y hxy ↦
    awayLift_injective D₀ (NeZero.ne D₀) (jK.injective
      ((haway_compat x).symm.trans ((congrArg (awayLift (M_big * D₀) hMD) hxy).trans (haway_compat y))))
  have hιO₀_alg_inj : Function.Injective (ιO₀.comp (algebraMap (𝓞 K₀) O₀)) :=
    hιO₀.comp fun _ _ hab ↦ Subtype.ext (by
      have h1 := congrArg (awayLift D₀ (NeZero.ne D₀)) hab
      rwa [awayLift_algebraMap, awayLift_algebraMap] at h1)
  let ιK₀ : K₀ →+* ℂ := IsFractionRing.lift (A := 𝓞 K₀) (K := K₀) hιO₀_alg_inj
  have hιK₀_O₀ (x : O₀) : ιK₀ (awayLift D₀ (NeZero.ne D₀) x) = ιO₀ x := by
    obtain ⟨k, a, hxa⟩ := IsLocalization.Away.surj (D₀ : 𝓞 K₀) x
    apply mul_right_cancel₀ (pow_ne_zero k (Nat.cast_ne_zero.mpr (NeZero.ne D₀) : (D₀ : ℂ) ≠ 0))
    calc ιK₀ (awayLift D₀ (NeZero.ne D₀) x) * (D₀ : ℂ) ^ k
        = ιK₀ (awayLift D₀ (NeZero.ne D₀) (x * (algebraMap (𝓞 K₀) O₀ (D₀ : 𝓞 K₀)) ^ k)) := by
            rw [map_mul, map_pow, awayLift_algebraMap, map_mul, map_pow]; simp
      _ = ιO₀ (algebraMap (𝓞 K₀) O₀ a) := by
            rw [hxa, awayLift_algebraMap]; exact IsFractionRing.lift_algebraMap hιO₀_alg_inj a
      _ = ιO₀ x * (D₀ : ℂ) ^ k := by rw [← hxa, map_mul, map_pow]; simp
  let _ : Algebra K₀ K₁ := jK.toAlgebra
  let _ : Algebra K₀ ℂ := ιK₀.toAlgebra
  let _ : Algebra.IsAlgebraic K₀ K₁ := Algebra.IsAlgebraic.of_finite K₀ K₁
  let ιK₁ : K₁ →ₐ[K₀] ℂ := IsAlgClosed.lift
  let ιO_big : O₁ →+* ℂ := ιK₁.toRingHom.comp (awayLift (M_big * D₀) hMD)
  have hιO_big_inj : Function.Injective ιO_big :=
    ιK₁.toRingHom.injective.comp (awayLift_injective (M_big * D₀) hMD)
  have hιO_comp : ιO_big.comp i_O = ιO₀ := RingHom.ext fun x ↦ by
    change ιK₁ (awayLift (M_big * D₀) hMD (i_O x)) = ιO₀ x
    rw [haway_compat x]
    change ιK₁ (algebraMap K₀ K₁ (awayLift D₀ (NeZero.ne D₀) x)) = ιO₀ x
    rw [ιK₁.commutes]; exact hιK₀_O₀ x
  let _ : Algebra (𝓞 K₀) (𝓞 K₁) := jO.toAlgebra
  let _ : Algebra.IsIntegral (𝓞 K₀) (𝓞 K₁) := ⟨hjO_int⟩
  have hbot_le : (⊥ : Ideal (𝓞 K₁)).comap jO ≤ S₀.v.1.asIdeal := fun a ha ↦ by
    rw [hjO_inj ((Ideal.mem_bot.mp ha).trans (map_zero jO).symm)]; exact Ideal.zero_mem _
  obtain ⟨Q, -, hQ_prime, hQ_over⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (R := 𝓞 K₀) (S := 𝓞 K₁)
      S₀.v.1.asIdeal (⊥ : Ideal (𝓞 K₁)) hbot_le
  have hp_mem_Q : (p : 𝓞 K₁) ∈ Q := by
    have h1 : (p : 𝓞 K₀) ∈ Q.under (𝓞 K₀) := by rw [hQ_over]; exact S₀.v.2
    simpa [Ideal.under_def, Ideal.mem_comap] using h1
  have hQ_ne_bot : Q ≠ ⊥ := fun h0 ↦ by
    rw [h0, Ideal.mem_bot] at hp_mem_Q
    exact (Nat.cast_ne_zero.mpr hp_prime.ne_zero : (p : 𝓞 K₁) ≠ 0) hp_mem_Q
  let v₁ : PrimesAbove K₁ p := ⟨⟨Q, hQ_prime, hQ_ne_bot⟩, hp_mem_Q⟩
  have hMD_not_Q : ((M_big * D₀ : ℕ) : 𝓞 K₁) ∉ Q := fun hmem ↦ by
    have hv_over := liesOver_intPrimeSpectrum v₁.2
    have hMD_in : ((M_big * D₀ : ℕ) : ℤ) ∈ Q.comap (algebraMap ℤ (𝓞 K₁)) := by simpa using hmem
    rw [← Ideal.under_def, ← hv_over.over] at hMD_in
    exact hp_big (Int.natCast_dvd_natCast.mp (Ideal.mem_span_singleton.mp hMD_in))
  have hdisj₁ : Disjoint (Submonoid.powers ((M_big * D₀ : ℕ) : 𝓞 K₁) : Set (𝓞 K₁)) (Q : Set (𝓞 K₁)) :=
    Set.disjoint_left.mpr fun _ ⟨k, hk⟩ hm ↦
      hMD_not_Q (hQ_prime.mem_of_pow_mem k (by dsimp at hk; rw [hk]; exact hm))
  let 𝔭₁ : Ideal O₁ := Q.map (algebraMap (𝓞 K₁) O₁)
  have h𝔭₁_prime : 𝔭₁.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers ((M_big * D₀ : ℕ) : 𝓞 K₁)) O₁
      Q hQ_prime hdisj₁
  have hp_mem_𝔭₁ : (p : O₁) ∈ 𝔭₁ := by
    simpa using Ideal.mem_map_of_mem (algebraMap (𝓞 K₁) O₁) hp_mem_Q
  have h𝔭₁_ne_bot : 𝔭₁ ≠ ⊥ := fun h0 ↦ by
    rw [h0, Ideal.mem_bot] at hp_mem_𝔭₁
    have _ : CharZero O₁ := charZero_cycAway (M_big * N₀) (M_big * D₀) hMD
    exact (Nat.cast_ne_zero.mpr hp_prime.ne_zero : (p : O₁) ≠ 0) hp_mem_𝔭₁
  let S_big : LocalCompletionSetup (M_big * N₀) (M_big * D₀) p hp_big :=
    ⟨v₁, 𝔭₁, rfl, h𝔭₁_prime, h𝔭₁_ne_bot, hp_mem_𝔭₁⟩
  have h𝔭_over : S_big.𝔭.comap i_O = S₀.𝔭 := by
    ext x
    obtain ⟨k, a, hxa⟩ := IsLocalization.Away.surj (D₀ : 𝓞 K₀) x
    have hD0_not0 : (D₀ : O₀) ∉ S₀.𝔭 := fun h ↦
      S₀.h𝔭_prime.ne_top (Ideal.eq_top_of_isUnit_mem S₀.𝔭 h (isUnit_natCast_cycAway_of_dvd N₀ D₀ D₀ dvd_rfl))
    have hD0_not1 : i_O (D₀ : O₀) ∉ S_big.𝔭 := fun h ↦
      S_big.h𝔭_prime.ne_top (Ideal.eq_top_of_isUnit_mem S_big.𝔭 h
        ((isUnit_natCast_cycAway_of_dvd N₀ D₀ D₀ dvd_rfl).map i_O))
    have h1 : x ∈ S_big.𝔭.comap i_O ↔ algebraMap (𝓞 K₀) O₀ a ∈ S_big.𝔭.comap i_O := by
      rw [← hxa, Ideal.mem_comap, Ideal.mem_comap, map_mul, map_pow, S_big.h𝔭_prime.mul_mem_iff_mem_or_mem]
      exact ⟨Or.inl, fun h ↦ h.resolve_right fun hp ↦ hD0_not1 (S_big.h𝔭_prime.mem_of_pow_mem k (by simpa using hp))⟩
    have h2 : x ∈ S₀.𝔭 ↔ algebraMap (𝓞 K₀) O₀ a ∈ S₀.𝔭 := by
      rw [← hxa, S₀.h𝔭_prime.mul_mem_iff_mem_or_mem]
      exact ⟨Or.inl, fun h ↦ h.resolve_right fun hp ↦ hD0_not0 (S₀.h𝔭_prime.mem_of_pow_mem k (by simpa using hp))⟩
    rw [h1, h2, Ideal.mem_comap, hi_O_alg, S₀.h𝔭_eq]
    have hdisj₀ : Disjoint (Submonoid.powers (D₀ : 𝓞 K₀) : Set (𝓞 K₀)) (S₀.v.1.asIdeal : Set (𝓞 K₀)) :=
      Set.disjoint_left.mpr fun _ ⟨m, hm⟩ hmem ↦
        S₀.D_notMem_v (S₀.v.1.isPrime.mem_of_pow_mem m (by dsimp at hm; rw [hm]; exact hmem))
    have hcomap₁ := IsLocalization.under_map_of_isPrime_disjoint
      (Submonoid.powers ((M_big * D₀ : ℕ) : 𝓞 K₁)) O₁ hQ_prime hdisj₁
    have hcomap₀ := IsLocalization.under_map_of_isPrime_disjoint
      (Submonoid.powers (D₀ : 𝓞 K₀)) O₀ S₀.v.1.isPrime hdisj₀
    change jO a ∈ (Q.map (algebraMap (𝓞 K₁) O₁)).under (𝓞 K₁) ↔
      a ∈ (S₀.v.1.asIdeal.map (algebraMap (𝓞 K₀) O₀)).under (𝓞 K₀)
    rw [hcomap₁, hcomap₀, ← hQ_over]; rfl
  let i_loc : S₀.RLoc →+* S_big.RLoc := Localization.localRingHom S₀.𝔭 S_big.𝔭 i_O h𝔭_over.symm
  have hi_loc_comp : i_loc.comp (algebraMap O₀ S₀.RLoc) = (algebraMap O₁ S_big.RLoc).comp i_O :=
    RingHom.ext fun x ↦ Localization.localRingHom_to_map S₀.𝔭 S_big.𝔭 i_O h𝔭_over.symm x
  have hi_loc_inj : Function.Injective i_loc := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨⟨a, s⟩, hmk⟩ := IsLocalization.mk'_surjective S₀.𝔭.primeCompl z
    dsimp only at hmk
    have hsp := IsLocalization.mk'_spec (S := S₀.RLoc) a s
    have ha0 : algebraMap O₁ S_big.RLoc (i_O a) = 0 := by
      have h1 := congrArg i_loc (hmk ▸ hsp)
      rw [map_mul, hz, zero_mul, ← RingHom.comp_apply i_loc, hi_loc_comp, RingHom.comp_apply] at h1
      exact h1.symm
    have ha0' : a = 0 :=
      hi_O_inj ((IsLocalization.injective S_big.RLoc S_big.𝔭.primeCompl_le_nonZeroDivisors
        (ha0.trans (map_zero _).symm)).trans (map_zero i_O).symm)
    rw [← hmk, ha0', IsLocalization.mk'_zero]
  have hmax_le : (maximalIdeal S₀.RLoc).map i_loc ≤ maximalIdeal S_big.RLoc :=
    Ideal.map_le_iff_le_comap.mpr fun x hx ↦ (mem_maximalIdeal _).mpr fun hu ↦
      (mem_maximalIdeal _).mp hx (isUnit_of_map_unit i_loc x hu)
  let i_unr : S₀.OUnr →+* S_big.OUnr :=
    adicCompletionLiftQuotHom (maximalIdeal S₀.RLoc) (maximalIdeal S_big.RLoc) i_loc hmax_le
  have _ : IsDiscreteValuationRing S_big.RLoc :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain O₁ S_big.h𝔭_ne_bot S_big.RLoc
  have hi_unr_inj : Function.Injective i_unr :=
    injective_adicCompletion_of_dvr i_loc hi_loc_inj hmax_le
  have hi_unr_of (r : S₀.RLoc) :
      i_unr (AdicCompletion.of (maximalIdeal S₀.RLoc) S₀.RLoc r) =
        AdicCompletion.of (maximalIdeal S_big.RLoc) S_big.RLoc (i_loc r) := by
    ext n; exact adicCompletionLiftQuotHom_val _ _ i_loc hmax_le (AdicCompletion.of _ _ r) n r rfl
  have hi_unr_comp : i_unr.comp S₀.toUnr = S_big.toUnr.comp i_O := RingHom.ext fun x ↦ by
    change i_unr (AdicCompletion.of _ _ (algebraMap O₀ S₀.RLoc x)) =
      AdicCompletion.of _ _ (algebraMap O₁ S_big.RLoc (i_O x))
    rw [hi_unr_of, ← RingHom.comp_apply i_loc, hi_loc_comp, RingHom.comp_apply]
  have hi_unr_int : i_unr.IsIntegral := by
    let _ : Algebra ℤ_[p] S₀.OUnr := S₀.algebraPadicInt
    let _ : Algebra ℤ_[p] S_big.OUnr := S_big.algebraPadicInt
    have _ : Module.Finite ℤ_[p] S_big.OUnr := S_big.moduleFinite_padicInt
    have _ : IsHausdorff (maximalIdeal S_big.OUnr) S_big.OUnr :=
      S_big.isAdicComplete_oUnr.toIsHausdorff
    have hp_mem_unr : (p : S_big.OUnr) ∈ maximalIdeal S_big.OUnr := by
      have hp1 : (p : S_big.RLoc) ∈ maximalIdeal S_big.RLoc := by
        rw [← Localization.AtPrime.map_eq_maximalIdeal]
        simpa using Ideal.mem_map_of_mem (algebraMap O₁ S_big.RLoc) S_big.hp_mem
      rw [AdicCompletion.maximalIdeal_eq_map (R := S_big.RLoc)]
      simpa using Ideal.mem_map_of_mem (algebraMap S_big.RLoc S_big.OUnr) hp1
    exact isIntegral_of_padicInt_finite i_unr
      (ringHom_eq_of_isHausdorff_padicInt' (maximalIdeal S_big.OUnr) hp_mem_unr
        (i_unr.comp (algebraMap ℤ_[p] S₀.OUnr)) (algebraMap ℤ_[p] S_big.OUnr))
  have hO_big_quot_fin :
      let _ : Algebra O₀ O₁ := i_O.toAlgebra
      Module.Finite O₀ (O₁ ⧸ S₀.𝔭.map i_O) := by
    let _ : Algebra O₀ O₁ := i_O.toAlgebra
    have hsurj : Function.Surjective
        ((Ideal.Quotient.mk (S₀.𝔭.map i_O)).comp (algebraMap (𝓞 K₁) O₁)) := by
      intro y
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨k, b, hzb⟩ := IsLocalization.Away.surj ((M_big * D₀ : ℕ) : 𝓞 K₁) z
      have hcop : Nat.Coprime ((M_big * D₀) ^ k) p :=
        (hp_prime.coprime_iff_not_dvd.mpr hp_big).symm.pow_left k
      let u : ℤ := Int.gcdA (((M_big * D₀) ^ k : ℕ) : ℤ) (p : ℤ)
      let v : ℤ := Int.gcdB (((M_big * D₀) ^ k : ℕ) : ℤ) (p : ℤ)
      have hbez : (((M_big * D₀) ^ k : ℕ) : ℤ) * u + (p : ℤ) * v = 1 := by
        have h := Int.gcd_eq_gcd_ab (((M_big * D₀) ^ k : ℕ) : ℤ) (p : ℤ)
        rw [Int.gcd_natCast_natCast, hcop, Nat.cast_one] at h; exact h.symm
      refine ⟨b * (u : 𝓞 K₁), ?_⟩
      change Ideal.Quotient.mk (S₀.𝔭.map i_O) (algebraMap (𝓞 K₁) O₁ (b * (u : 𝓞 K₁))) =
        Ideal.Quotient.mk (S₀.𝔭.map i_O) z
      rw [Ideal.Quotient.eq]
      have hbezO1 : (algebraMap (𝓞 K₁) O₁ ((M_big * D₀ : ℕ) : 𝓞 K₁)) ^ k * (u : O₁) - 1 =
          -((v : O₁) * (p : O₁)) := by
        have h1 := congrArg (Int.cast (R := O₁)) hbez
        push_cast at h1 ⊢; linear_combination h1
      have hdiff : algebraMap (𝓞 K₁) O₁ (b * (u : 𝓞 K₁)) - z = -(z * (v : O₁) * i_O (p : O₀)) := by
        calc algebraMap (𝓞 K₁) O₁ (b * (u : 𝓞 K₁)) - z
            = z * ((algebraMap (𝓞 K₁) O₁ ((M_big * D₀ : ℕ) : 𝓞 K₁)) ^ k * (u : O₁) - 1) := by
                rw [map_mul, map_intCast, ← hzb]; ring
          _ = -(z * (v : O₁) * i_O (p : O₀)) := by rw [hbezO1, map_natCast]; ring
      rw [hdiff]
      exact Submodule.neg_mem _ (Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem i_O S₀.hp_mem))
    let fZ : 𝓞 K₁ →ₗ[ℤ] (O₁ ⧸ S₀.𝔭.map i_O) :=
      ((Ideal.Quotient.mk (S₀.𝔭.map i_O)).comp (algebraMap (𝓞 K₁) O₁)).toIntLinearMap
    have _ : Module.Finite ℤ (O₁ ⧸ S₀.𝔭.map i_O) := Module.Finite.of_surjective fZ hsurj
    exact Module.Finite.of_restrictScalars_finite ℤ O₀ (O₁ ⧸ S₀.𝔭.map i_O)
  have exists_zeta_in_big : ∀ {M : ℕ}, M ∣ M_big * N₀ → ∀ (z : ℂ), z ^ M = 1 →
      ∃ ζ : O₁ˣ, ιO_big ζ = z := by
    intro M hMdvd z hz
    let _ : IsCyclotomicExtension {M_big * N₀} ℚ K₁ :=
      CyclotomicField.isCyclotomicExtension (M_big * N₀) ℚ
    obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot ℚ K₁
      (Set.mem_singleton (M_big * N₀)) hMN
    let ζO : 𝓞 K₁ := ⟨ζ, ⟨Polynomial.X ^ (M_big * N₀) - 1,
      Polynomial.monic_X_pow_sub_C _ hMN, by simp [hζ.pow_eq_one]⟩⟩
    have hζO_pow : ζO ^ (M_big * N₀) = 1 :=
      Subtype.ext ((map_pow (algebraMap (𝓞 K₁) K₁) ζO (M_big * N₀)).trans hζ.pow_eq_one)
    let ζO_u : (𝓞 K₁)ˣ := ⟨ζO, ζO ^ (M_big * N₀ - 1),
      by rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hMN), hζO_pow],
      by rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hMN), hζO_pow]⟩
    have hζC : IsPrimitiveRoot (ιK₁ ζ) (M_big * N₀) := hζ.map_of_injective ιK₁.toRingHom.injective
    obtain ⟨q, hq⟩ := hMdvd
    obtain ⟨a, -, ha⟩ := hζC.eq_pow_of_pow_eq_one (by rw [hq, pow_mul, hz, one_pow])
    refine ⟨Units.map (algebraMap (𝓞 K₁) O₁).toMonoidHom (ζO_u ^ a), ?_⟩
    change ιK₁ (awayLift (M_big * D₀) hMD (algebraMap (𝓞 K₁) O₁ ((ζO_u ^ a : (𝓞 K₁)ˣ) : 𝓞 K₁))) = z
    rw [awayLift_algebraMap]; push_cast; rw [map_pow]; exact ha
  exact ⟨{
    hp_big := hp_big, i_O := i_O, hi_O_inj := hi_O_inj, ιO_big := ιO_big,
    hιO_big_inj := hιO_big_inj, hιO_comp := hιO_comp, S_big := S_big,
    h𝔭_over := h𝔭_over, i_loc := i_loc, instLocal_loc := inferInstance,
    hi_loc_inj := hi_loc_inj, hi_loc_comp := hi_loc_comp, i_unr := i_unr,
    hi_unr_inj := hi_unr_inj, hi_unr_int := hi_unr_int, hi_unr_comp := hi_unr_comp,
    hO_big_quot_fin := hO_big_quot_fin, exists_zeta_in_big := exists_zeta_in_big }⟩

end HigherLevelBase

end Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
