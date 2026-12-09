module

public import Lib.HilbertModularForms.Interface.EisensteinConstTerms
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsChar
import Lib.TateThesis.HeckeTheorem
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Sheaves.Presheaf
import TauCeti.NumberTheory.NumberField.Global.RayClass.ClassNumber

/-!
# Shared Euler-factor continuation and narrow ray class cardinality helpers

Defines `eulerDepletedL`, proves its meromorphic continuation on `ℂ \ {1}` with a uniform simple-pole
residue `r₀` (nonzero only for the trivial character), and proves the narrow ray class group index
identity `card_narrowRayClassGroup_mul_unitIndex` via `TauCeti.GlobalNumberFields.card_rayClassGroup_mul_index`.
-/

@[expose] public section
noncomputable section

open Complex Filter IsDedekindDomain NumberField TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Euler-depleted Hecke L-function `L_𝔪(χ, w)` removing primes `v ∣ 𝔪` not dividing the conductor. -/
def eulerDepletedL {𝔪 : (Ideal (𝓞 F))⁰} (χ : NarrowRayClassGroup 𝔪 →* ℂˣ) (w : ℂ) : ℂ :=
  rayCharLValue χ w *
    ∏ v ∈ primesDivNotDiv 𝔪 (finiteConductor0 χ),
      ((1 : ℂ) - rayCharPrimEval χ v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-w))

omit [NumberField.IsTotallyReal F] in
private lemma rayCharToMathlibHecke_eq_one_iff {𝔪 : (Ideal (𝓞 F))⁰}
    (χ : NarrowRayClassGroup 𝔪 →* ℂˣ) :
    rayCharToMathlibHecke χ = 1 ↔ χ = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; ext c; simp [rayCharToMathlibHecke]⟩
  apply TauCeti.GlobalNumberFields.HeckeCharacter.ofRayClassCharacter_injective (narrowRayModulus 𝔪)
  ext1 c
  exact Units.ext (by simpa [rayCharToMathlibHecke] using DFunLike.congr_fun h c)

omit [NumberField.IsTotallyReal F] in
private lemma rayCharLValue_one_eq {𝔪 : (Ideal (𝓞 F))⁰} (w : ℂ) :
    rayCharLValue (1 : NarrowRayClassGroup 𝔪 →* ℂˣ) w =
      (1 : GroundTheory.Global.HeckeCharacter F).continuedLFunction w := by
  have hchar : rayCharToMathlibHecke (1 : NarrowRayClassGroup 𝔪 →* ℂˣ) = 1 :=
    (rayCharToMathlibHecke_eq_one_iff 1).mpr rfl
  simp only [rayCharLValue, hchar, New.Tower.heckeLContinued, New.Tower.toAlpogeHecke_one]

omit [NumberField.IsTotallyReal F] in
private lemma primesDivNotDiv_one (𝔪 : (Ideal (𝓞 F))⁰) :
    primesDivNotDiv 𝔪 (finiteConductor0 (1 : NarrowRayClassGroup 𝔪 →* ℂˣ)) =
      (narrowRayModulus 𝔪).support := by
  classical
  have hsupp : (narrowRayModulus (finiteConductor0 (1 : NarrowRayClassGroup 𝔪 →* ℂˣ))).support = ∅ := by
    ext v
    rw [Modulus.mem_support_iff, narrowRayModulus_finitePart]
    change v.asIdeal ∣ (RayClassCharacter.conductor (1 : RayClassCharacter (narrowRayModulus 𝔪))).finitePart ↔ _
    rw [RayClassCharacter.conductor_one, Modulus.one_finitePart, ← Ideal.one_eq_top]
    simpa using v.prime.not_dvd_one
  rw [primesDivNotDiv, hsupp, Finset.sdiff_empty]

omit [NumberField.IsTotallyReal F] in
private lemma rayCharPrimEval_one {𝔪 : (Ideal (𝓞 F))⁰} (v : HeightOneSpectrum (𝓞 F)) :
    rayCharPrimEval (1 : NarrowRayClassGroup 𝔪 →* ℂˣ) v = 1 := by
  have hchar : rayCharToMathlibHecke (1 : NarrowRayClassGroup 𝔪 →* ℂˣ) =
      rayCharToMathlibHecke (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) := by
    rw [(rayCharToMathlibHecke_eq_one_iff _).mpr rfl, (rayCharToMathlibHecke_eq_one_iff _).mpr rfl]
  have hndvd : ¬ v.asIdeal ∣ (1 : (Ideal (𝓞 F))⁰).1 := by
    change ¬ v.asIdeal ∣ (1 : Ideal (𝓞 F))
    exact v.prime.not_dvd_one
  rw [rayCharPrimEval_eq_of_hecke hchar, rayCharPrimEval_eq_charOnIdeal _ hndvd]
  have hmem : v.asIdeal ∈ integralIdealsPrimeTo (narrowRayModulus (1 : (Ideal (𝓞 F))⁰)) :=
    TauCeti.NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mpr
      (Ideal.isPrimeTo_asIdeal_iff.mpr (by
        rw [Finset.mem_coe, Modulus.mem_support_iff, narrowRayModulus_finitePart]
        exact hndvd))
  simp [charOnIdeal, hmem]

omit [NumberField.IsTotallyReal F] in
private lemma differentiable_eulerDepletedFactor {𝔪 : (Ideal (𝓞 F))⁰}
    (χ : NarrowRayClassGroup 𝔪 →* ℂˣ) :
    Differentiable ℂ (fun w : ℂ ↦ ∏ v ∈ primesDivNotDiv 𝔪 (finiteConductor0 χ),
      ((1 : ℂ) - rayCharPrimEval χ v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-w))) := by
  classical
  have hprod : ∀ S : Finset (HeightOneSpectrum (𝓞 F)), Differentiable ℂ (fun w : ℂ ↦
      ∏ v ∈ S, ((1 : ℂ) - rayCharPrimEval χ v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-w))) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [differentiable_const]
    | insert v S hv ih =>
      simp_rw [Finset.prod_insert hv]
      have hne : (Ideal.absNorm v.asIdeal : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)
      exact ((differentiable_const _).sub
        ((differentiable_const _).mul (differentiable_id.neg.const_cpow (Or.inl hne)))).mul ih
  exact hprod _

/-- Uniform meromorphic continuation of `eulerDepletedL χ` on `ℂ \ {1}` with at most a simple pole
at `w = 1` whose residue is `r₀ * ∏_{v ∣ 𝔪} (1 - N v⁻¹)` for `χ = 1` and `0` otherwise. -/
theorem exists_eulerDepletedL_continuation :
    ∃ r₀ : ℂ, ∀ (𝔪 : (Ideal (𝓞 F))⁰) (χ : NarrowRayClassGroup 𝔪 →* ℂˣ),
      DifferentiableOn ℂ (eulerDepletedL χ) ({(1 : ℂ)}ᶜ) ∧
      ∃ W : ℂ → ℂ,
        DifferentiableAt ℂ W 1 ∧
        (∀ w : ℂ, w ≠ 1 → W w = (w - 1) * eulerDepletedL χ w) ∧
        W 1 =
          open Classical in
          if χ = 1 then
            r₀ * ∏ v ∈ (narrowRayModulus 𝔪).support,
              ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ)⁻¹)
          else 0 := by
  classical
  let χ₀ : GroundTheory.Global.HeckeCharacter F := 1
  have hτ : ∀ x : GroundTheory.Global.IdeleGroup F,
      (χ₀.toIdele x : ℂ) = ((GroundTheory.Global.IdeleGroup.ideleModule F x : ℝ) : ℂ) ^ (((0 : ℝ) : ℂ) * I) :=
    fun x ↦ by
      have hx : χ₀.toIdele x = 1 := rfl
      rw [hx, Circle.coe_one, ofReal_zero, zero_mul, cpow_zero]
  let h : ℂ → ℂ := fun s ↦ (χ₀.discrNormConductor : ℂ) ^ (-(s / 2)) * (χ₀.gammaFactor s)⁻¹
  have h_tendsto : Tendsto h (𝓝[≠] 1) (𝓝 (h 1)) :=
    (χ₀.differentiable_cpow_mul_gammaFactor_inv 1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨rc, hrc⟩ : ∃ rc : ℂ, Tendsto (fun s ↦ (s - 1) * χ₀.completedLFunction s) (𝓝[≠] 1) (𝓝 rc) :=
    ⟨_, by simpa using GroundTheory.Global.HeckeCharacter.tendsto_mul_completedLFunction_one_sub_of_forall hτ⟩
  have h_lim : Tendsto (fun w ↦ (w - 1) * χ₀.continuedLFunction w) (𝓝[≠] 1) (𝓝 (h 1 * rc)) := by
    refine (h_tendsto.mul hrc).congr' ?_
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (isOpen_compl_singleton.mem_nhds (one_ne_zero : (1 : ℂ) ≠ 0))] with w hw
    rw [GroundTheory.Global.HeckeCharacter.continuedLFunction_of_ne hτ (by simpa using hw)]
    simp only [h, GroundTheory.Global.HeckeCharacter.normalizedLFunction]
    ring
  refine ⟨h 1 * rc, fun 𝔪 χ ↦ ?_⟩
  have hdiff_L : DifferentiableOn ℂ (rayCharLValue χ) ({(1 : ℂ)}ᶜ) :=
    New.Tower.heckeLContinued_differentiableOn _ _
  have hdiff_E : DifferentiableOn ℂ (eulerDepletedL χ) ({(1 : ℂ)}ᶜ) :=
    hdiff_L.mul (differentiable_eulerDepletedFactor χ).differentiableOn
  refine ⟨hdiff_E, ?_⟩
  by_cases hχ : χ = 1
  · subst hχ
    let P : ℂ → ℂ := fun w ↦ ∏ v ∈ primesDivNotDiv 𝔪 (finiteConductor0 (1 : NarrowRayClassGroup 𝔪 →* ℂˣ)),
      ((1 : ℂ) - rayCharPrimEval (1 : NarrowRayClassGroup 𝔪 →* ℂˣ) v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-w))
    have hP1 : P 1 = ∏ v ∈ (narrowRayModulus 𝔪).support,
        ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ)⁻¹) := by
      dsimp only [P]
      rw [primesDivNotDiv_one]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      rw [rayCharPrimEval_one, one_mul, cpow_neg_one]
    let g : ℂ → ℂ := fun w ↦ (w - 1) * eulerDepletedL (1 : NarrowRayClassGroup 𝔪 →* ℂˣ) w
    let W : ℂ → ℂ := Function.update g 1 (h 1 * rc * P 1)
    have hP_ten : Tendsto P (𝓝[≠] 1) (𝓝 (P 1)) :=
      ((differentiable_eulerDepletedFactor (1 : NarrowRayClassGroup 𝔪 →* ℂˣ) 1).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds
    have hg_ten : Tendsto g (𝓝[≠] 1) (𝓝 (h 1 * rc * P 1)) := by
      refine (h_lim.mul hP_ten).congr fun w ↦ ?_
      dsimp only [g, eulerDepletedL, P]
      rw [rayCharLValue_one_eq]
      ring
    have hW_diff_compl : DifferentiableOn ℂ W (Set.univ \ {1}) := by
      rw [← Set.compl_eq_univ_sdiff]
      refine ((differentiableOn_id.sub_const 1).mul hdiff_E).congr ?_
      intro w hw
      have hw1 : w ≠ 1 := by simpa using hw
      exact Function.update_of_ne hw1 _ g
    have hW_cont : ContinuousAt W 1 := by
      rw [continuousAt_update_same]
      exact hg_ten
    have hW_diff : DifferentiableAt ℂ W 1 :=
      ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff Filter.univ_mem).mp
        ⟨hW_diff_compl, hW_cont⟩).differentiableAt Filter.univ_mem
    refine ⟨W, hW_diff, fun w hw ↦ Function.update_of_ne hw _ g, ?_⟩
    simp [W, hP1]
  · have hχ_hecke : rayCharToMathlibHecke χ ≠ 1 := mt (rayCharToMathlibHecke_eq_one_iff χ).mp hχ
    have hdiff_full : Differentiable ℂ (eulerDepletedL χ) :=
      (New.Tower.heckeLContinued_differentiable _ _ hχ_hecke).mul (differentiable_eulerDepletedFactor χ)
    refine ⟨fun w ↦ (w - 1) * eulerDepletedL χ w,
      ((differentiable_id.sub_const 1).mul hdiff_full) 1, fun _ _ ↦ rfl, ?_⟩
    simp [hχ]

omit [NumberField.IsTotallyReal F] in
private lemma card_units_quotient_pow_mul_card_quotient (P : Ideal (𝓞 F)) [P.IsMaximal]
    (hP0 : P ≠ ⊥) {e : ℕ} (he : e ≠ 0) :
    Nat.card (𝓞 F ⧸ P ^ e)ˣ * Nat.card (𝓞 F ⧸ P) + Nat.card (𝓞 F ⧸ P ^ e) =
      Nat.card (𝓞 F ⧸ P ^ e) * Nat.card (𝓞 F ⧸ P) := by
  classical
  have hle_pow : P ^ e ≤ P := Ideal.pow_le_self he
  let f : 𝓞 F ⧸ P ^ e →+* 𝓞 F ⧸ P := Ideal.Quotient.factor hle_pow
  have hsurj : Function.Surjective f.toAddMonoidHom := Ideal.Quotient.factor_surjective hle_pow
  have hA : Nat.card (𝓞 F ⧸ P ^ e) =
      Nat.card f.toAddMonoidHom.ker * Nat.card (𝓞 F ⧸ P) :=
    (AddSubgroup.card_ker_mul_card_of_surjective (f := f.toAddMonoidHom) hsurj).symm
  have hunit_iff : ∀ x : 𝓞 F ⧸ P ^ e, IsUnit x ↔ f x ≠ 0 := fun x ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [show f (Ideal.Quotient.mk (P ^ e) a) = Ideal.Quotient.mk P a from rfl,
      Ne, Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · rintro ⟨u, hu⟩ haP
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective u.inv
      have hmul : Ideal.Quotient.mk (P ^ e) (a * b) = 1 := by
        rw [map_mul, ← hu, hb]
        exact u.mul_inv
      have hmem : 1 - a * b ∈ P := hle_pow (Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, map_one, hmul, sub_self]))
      have h1 : (1 : 𝓞 F) ∈ P := by simpa using P.add_mem hmem (P.mul_mem_right b haP)
      exact Ideal.IsMaximal.ne_top inferInstance ((Ideal.eq_top_iff_one P).mpr h1)
    · intro haP
      have hcop : IsCoprime (Ideal.span {a}) P := Ideal.isCoprime_iff_sup_eq.mpr <| by
        by_contra hne
        have heq : P = Ideal.span {a} ⊔ P := Ideal.IsMaximal.eq_of_le inferInstance hne le_sup_right
        exact haP (heq ▸ Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton a)))
      have htop : Ideal.span {a} ⊔ P ^ e = ⊤ :=
        Ideal.isCoprime_iff_sup_eq.mp (hcop.pow_right (n := e))
      obtain ⟨b, c, hc, hbc⟩ := Ideal.mem_span_singleton_sup.mp (htop ▸ Submodule.mem_top : (1 : 𝓞 F) ∈ _)
      refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk (P ^ e) b, ?_⟩
      rw [← map_mul, mul_comm a b, ← add_zero (Ideal.Quotient.mk (P ^ e) (b * a)),
        ← Ideal.Quotient.eq_zero_iff_mem.mpr hc, ← map_add, hbc, map_one]
  let eqv_sum : (𝓞 F ⧸ P ^ e) ≃ (𝓞 F ⧸ P ^ e)ˣ ⊕ f.toAddMonoidHom.ker :=
    { toFun := fun x ↦ if hx : f x = 0 then Sum.inr ⟨x, hx⟩ else Sum.inl ((hunit_iff x).mpr hx).unit
      invFun := fun s ↦ match s with | Sum.inl u => (u : 𝓞 F ⧸ P ^ e) | Sum.inr y => y.1
      left_inv := fun x ↦ by by_cases hx : f x = 0 <;> simp [hx]
      right_inv := fun s ↦ by
        rcases s with u | ⟨y, hy⟩
        · have hu : f (u : 𝓞 F ⧸ P ^ e) ≠ 0 := (hunit_iff _).mp u.isUnit
          simp [hu]
        · have hy' : f y = 0 := hy
          simp [hy'] }
  have : Finite (𝓞 F ⧸ P ^ e) := Ring.HasFiniteQuotients.finiteQuotient (pow_ne_zero e hP0)
  have hsum : Nat.card (𝓞 F ⧸ P ^ e) =
      Nat.card (𝓞 F ⧸ P ^ e)ˣ + Nat.card f.toAddMonoidHom.ker := by
    rw [Nat.card_congr eqv_sum, Nat.card_sum]
  calc Nat.card (𝓞 F ⧸ P ^ e)ˣ * Nat.card (𝓞 F ⧸ P) + Nat.card (𝓞 F ⧸ P ^ e)
      = Nat.card (𝓞 F ⧸ P ^ e)ˣ * Nat.card (𝓞 F ⧸ P) +
          Nat.card f.toAddMonoidHom.ker * Nat.card (𝓞 F ⧸ P) := by rw [hA]
    _ = (Nat.card (𝓞 F ⧸ P ^ e)ˣ + Nat.card f.toAddMonoidHom.ker) * Nat.card (𝓞 F ⧸ P) := by ring
    _ = Nat.card (𝓞 F ⧸ P ^ e) * Nat.card (𝓞 F ⧸ P) := by rw [hsum]

/-- Narrow ray class number formula in complex Euler-product form:
`|Cl⁺(𝔪)| * [𝓞_Fˣ : U_𝔪⁺] = |Cl(F)| * 2^g * N(𝔪) * ∏_{v ∣ 𝔪} (1 - N v⁻¹)`. -/
theorem card_narrowRayClassGroup_mul_unitIndex (𝔪 : (Ideal (𝓞 F))⁰) :
    (Nat.card (NarrowRayClassGroup 𝔪) : ℂ) *
        ((unitsCongruenceSubgroup (narrowRayModulus 𝔪)).index : ℂ) =
      (Nat.card (ClassGroup (𝓞 F)) : ℂ) *
        (2 : ℂ) ^ Fintype.card (InfinitePlace F) *
        (Ideal.absNorm 𝔪.1 : ℂ) *
        ∏ v ∈ (narrowRayModulus 𝔪).support,
          ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ)⁻¹) := by
  classical
  let 𝔪_mod := narrowRayModulus 𝔪
  have hrcn := congrArg (Nat.cast : ℕ → ℂ) (card_rayClassGroup_mul_index 𝔪_mod)
  push_cast at hrcn
  have hinf : 𝔪_mod.infinitePart.card = Fintype.card (InfinitePlace F) := by
    have h1 : 𝔪_mod.infinitePart = Finset.univ :=
      Finset.eq_univ_of_forall fun w ↦ mem_narrowModulus_infinitePart w
    rw [h1, Finset.card_univ]
    exact Fintype.card_congr (Equiv.subtypeUnivEquiv NumberField.IsTotallyReal.isReal)
  have h𝔪0 : 𝔪.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔪.2
  let S := 𝔪_mod.support
  let e := 𝔪_mod.exponent
  have hprod_S : ∏ v ∈ S, v.asIdeal ^ e v = 𝔪.1 := by
    have hnf := Ideal.prod_normalizedFactors_eq_self h𝔪0
    have hcnt := (Finset.prod_multiset_map_count
      (UniqueFactorizationMonoid.normalizedFactors 𝔪.1) (id : Ideal (𝓞 F) → Ideal (𝓞 F))).symm
    rw [Multiset.map_id, hnf] at hcnt
    rw [← hcnt]
    refine Finset.prod_bij (fun v _ ↦ v.asIdeal) ?_ ?_ ?_ ?_
    · intro v hv
      rw [Multiset.mem_toFinset, ← Multiset.count_pos]
      change 0 < (UniqueFactorizationMonoid.normalizedFactors 𝔪_mod.finitePart).count v.asIdeal
      rw [Modulus.count_normalizedFactors_finitePart 𝔪_mod v]
      exact Nat.pos_of_ne_zero ((Modulus.mem_support_iff_exponent_ne_zero 𝔪_mod v).mp hv)
    · intro v₁ _ v₂ _ h
      exact HeightOneSpectrum.ext h
    · intro P hP
      rw [Multiset.mem_toFinset] at hP
      have hP_prime : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
      have hP_ne0 : P ≠ ⊥ := hP_prime.ne_zero
      refine ⟨⟨P, Ideal.isPrime_of_prime hP_prime, hP_ne0⟩, ?_, rfl⟩
      rw [Modulus.mem_support_iff_exponent_ne_zero, ← Modulus.count_normalizedFactors_finitePart 𝔪_mod]
      exact (Multiset.count_pos.mpr hP).ne'
    · intro v _
      dsimp only [e, id]
      rw [← Modulus.count_normalizedFactors_finitePart 𝔪_mod v]
      rfl
  have hprod_sub : ∏ v : S, v.1.asIdeal ^ e v.1 = 𝔪.1 := by
    rw [Finset.prod_coe_sort S (fun v ↦ v.asIdeal ^ e v)]
    exact hprod_S
  let eqv := HeightOneSpectrum.quotientEquivPiOfProdEq 𝔪.1 (fun v : S ↦ v.1) (fun v : S ↦ e v.1)
    (fun _ _ h ↦ Subtype.coe_injective.ne h) hprod_sub
  let u_eqv := (Units.mapEquiv eqv.toMulEquiv).trans MulEquiv.piUnits
  have hcard_units : Nat.card (𝓞 F ⧸ 𝔪.1)ˣ = ∏ v : S, Nat.card (𝓞 F ⧸ v.1.asIdeal ^ e v.1)ˣ := by
    rw [Nat.card_congr u_eqv.toEquiv, Nat.card_pi]
  have hlocal : ∀ v : S,
      (Nat.card (𝓞 F ⧸ v.1.asIdeal ^ e v.1)ˣ : ℂ) =
        (Ideal.absNorm (v.1.asIdeal ^ e v.1) : ℂ) * ((1 : ℂ) - (Ideal.absNorm v.1.asIdeal : ℂ)⁻¹) := by
    intro v
    have he : e v.1 ≠ 0 := (Modulus.mem_support_iff_exponent_ne_zero 𝔪_mod v.1).mp v.2
    have := v.1.isMaximal
    have hpe0 : v.1.asIdeal ^ e v.1 ≠ ⊥ := pow_ne_zero _ v.1.ne_bot
    have hnat := congrArg (Nat.cast : ℕ → ℂ)
      (card_units_quotient_pow_mul_card_quotient v.1.asIdeal v.1.ne_bot he)
    push_cast at hnat
    have hN1 : (Nat.card (𝓞 F ⧸ v.1.asIdeal) : ℂ) = Ideal.absNorm v.1.asIdeal := by
      rw [Ideal.absNorm_of_ne_bot v.1.ne_bot, Submodule.cardQuot_apply]
    have hN2 : (Nat.card (𝓞 F ⧸ v.1.asIdeal ^ e v.1) : ℂ) = Ideal.absNorm (v.1.asIdeal ^ e v.1) := by
      rw [Ideal.absNorm_of_ne_bot hpe0, Submodule.cardQuot_apply]
    have hN1_ne : (Ideal.absNorm v.1.asIdeal : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr v.1.ne_bot)
    rw [hN1, hN2] at hnat
    field_simp [hN1_ne]
    linear_combination hnat
  have hunits_C : (Nat.card (𝓞 F ⧸ 𝔪.1)ˣ : ℂ) =
      (Ideal.absNorm 𝔪.1 : ℂ) * ∏ v ∈ S, ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ)⁻¹) := by
    rw [hcard_units, Nat.cast_prod]
    simp_rw [hlocal, Finset.prod_mul_distrib]
    congr 1
    · rw [← Nat.cast_prod, ← map_prod, hprod_sub]
    · exact Finset.prod_coe_sort S (fun v ↦ (1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ)⁻¹)
  change (Nat.card (NarrowRayClassGroup 𝔪) : ℂ) *
      ((unitsCongruenceSubgroup 𝔪_mod).index : ℂ) = _
  rw [hrcn, narrowRayModulus_finitePart, hinf, hunits_C]
  ring

end Lib.HilbertModularForms
