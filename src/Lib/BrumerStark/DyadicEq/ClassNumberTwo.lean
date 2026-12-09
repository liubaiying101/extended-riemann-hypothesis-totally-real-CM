module

public import Lib.BrumerStark.ClassNumber.SmoothedZetaLeading
import Lib.BrumerStark.ClassNumber.MinusFormula
import Lib.BrumerStark.DyadicEq.RayClassNorm
import Lib.ClassField.Places.ProfiniteGalois
import Lib.ClassField.Places.ValuationSubrings
import Lib.LFunctions.Factorization
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import TauCeti.Algebra.Star.Basic

/-!
# Exact `2`-Part of the `(S, T)` Class-Number Formula (Finding F-6, BS2 Prop. 4.1 `L358–361`)

For a finite abelian CM extension `K / F` of a totally real field `F`, finite disjoint prime sets
`S, T` of `F` with `S` nonempty, `T` unramified satisfying Condition (1), and complex conjugation
`cmConjAut F K` lying in the inertia group of every prime of `K` above `S`:

1. Every odd character of `K / F` is ramified at every `v ∈ S`, so `S`-depletion does not change
   `∏_{α odd} L_{S,T}(α, 0)`.
2. Every prime of `K^+` above `S` is totally ramified in `K / K^+` (`e = 2`), and
   `U_{K,S,T} = U_{K^+,S,T}`, giving the exact index ratio
   `#rayClassSubgroupS(K) = 2^{#S_K} · #rayClassSubgroupS(K^+)`.
3. Combining with `ClassNumber.padicValRat_two_of_prod_odd_smoothedLValueT_empty` and
   `RayClassNorm.card_rayClassS_quot_one_add_conj_mul` yields the exact `2`-adic valuation formula:
   `v_2(∏_{α odd} L_{S,T}(α, 0)) - [K^+ : ℚ] = (#S_K - 1) + v_2(#(Cl_S^T(K) / (1 + c_K) Cl_S^T(K)))`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields
open scoped NumberField nonZeroDivisors

namespace Lib.BrumerStark.DyadicEq

section ClassNumberTwo

variable (F K : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field K] [NumberField K] [NumberField.IsCMField K] [Algebra F K] [IsAbelianGalois F K]
  (S T : Finset (HeightOneSpectrum (𝓞 F)))

/-- When `c_K ∈ I_Q(K/F)` for every prime `Q` above `S`, every odd character of `K/F` is
ramified at every `v ∈ S`, so `∏_{α odd} L_{S,T}(α, 0) = ∏_{α odd} L_{∅,T}(α, 0)`. -/
theorem prod_odd_smoothedLValueT_eq_empty
    (hS_inert : ∀ v ∈ S, ∀ Q : Ideal (𝓞 K), Q.IsPrime → Q.LiesOver v.asIdeal →
      ∀ a : 𝓞 K, RingOfIntegers.mapRingEquiv (cmConjAut F K).toRingEquiv a - a ∈ Q) :
    ∏ α ∈ ClassNumber.oddGalChars F K, smoothedLValueT F K S T α =
      ∏ α ∈ ClassNumber.oddGalChars F K, smoothedLValueT F K ∅ T α := by
  classical
  rw [ClassNumber.prod_odd_smoothedLValueT_eq_mul_depletion F K S T]
  suffices h : ∏ α ∈ ClassNumber.oddGalChars F K, ∏ v ∈ S, ((1 : ℂ) -
      if (galCharToHecke F K α).IsUnramifiedAt v then (galCharToHecke F K α).localValue v else 0) = 1 by rw [h, mul_one]
  refine Finset.prod_eq_one fun α hα ↦ Finset.prod_eq_one fun v hv ↦ ?_
  obtain ⟨⟨Q, hQp, hQlo⟩⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 K)))
  let w : HeightOneSpectrum (𝓞 K) := ⟨Q, hQp, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩; have : w.asIdeal.LiesOver v.asIdeal := hQlo
  obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt F w.asIdeal w.ne_bot; have heq : galCharToHecke F K α = New.Tower.galCharToHecke F K α := by ext c; rfl
  have hc : (if (galCharToHecke F K α).IsUnramifiedAt v then (galCharToHecke F K α).localValue v else 0) =
      if w.asIdeal.inertia (K ≃ₐ[F] K) ≤ α.ker then (α σ : ℂ) else 0 := by
    convert (New.Tower.alpogeCoeff_asIdeal_eq (New.Tower.galCharToHecke F K α)
      (New.Tower.galCharToHecke_isFiniteOrder F K α) v).symm.trans (New.Tower.galCharToHecke_coeff_eq α v w hσ) using 2 <;> simp [heq]
  have hnot : ¬ w.asIdeal.inertia (K ≃ₐ[F] K) ≤ α.ker := fun hle ↦ by
    have h1' : α (cmConjAut F K) = 1 := hle (Ideal.mem_inertia.mpr fun a ↦ hS_inert v hv Q hQp hQlo a)
    have hneg := (Finset.mem_filter.mp hα).2; rw [h1'] at hneg; exact absurd (congrArg Units.val hneg) (by norm_num)
  rw [hc, ite_eq_right hnot, sub_zero]

omit [NumberField.IsTotallyReal F] [NumberField.IsCMField K] [IsAbelianGalois F K] in
private lemma mem_integralIdealsPrimeTo_of_liesOver {H : Type} [Field H] [NumberField H] [Algebra F H]
    (hST : Disjoint S T) {w : HeightOneSpectrum (𝓞 H)} {v : HeightOneSpectrum (𝓞 F)} (hv : v ∈ S) (hlo : w.asIdeal.LiesOver v.asIdeal) :
    w.asIdeal ∈ integralIdealsPrimeTo (smoothingModulusT F H T) := by
  rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff_sup_eq_top]; refine ⟨w.ne_bot, by_contra fun hne ↦ ?_⟩
  have hle : (smoothingModulusT F H T).finitePart ≤ w.asIdeal := by_contra fun hnot ↦ hnot (le_sup_right.trans (w.isMaximal.eq_of_le hne le_sup_left).symm.le)
  obtain ⟨u, hu, hule⟩ := w.isPrime.prod_le.mp (hle : ∏ u ∈ T, rayIdeal F H u ≤ w.asIdeal)
  exact Finset.disjoint_left.mp hST hv (HeightOneSpectrum.ext (u.isMaximal.eq_of_le v.isPrime.ne_top (by rw [hlo.over]; exact Ideal.map_le_iff_le_comap.mp hule)) ▸ hu)

private def mapPrimeToExt (I : integralIdealsPrimeTo (smoothingModulusT F (ClassNumber.cmMaximalReal F K) T)) :
    integralIdealsPrimeTo (smoothingModulusT F K T) :=
  ⟨I.1.map (algebraMap (𝓞 (ClassNumber.cmMaximalReal F K)) (𝓞 K)), by
    rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff_sup_eq_top]
    obtain ⟨hIne, hIsup⟩ := Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp I.2)
    refine ⟨mt (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective _ (𝓞 K))).mp hIne, ?_⟩
    rw [← map_rayIdealT_cmMaximalReal F K T, ← Ideal.map_sup, hIsup, Ideal.map_top]⟩

private def rayClassExt :
    RayClassGroup (smoothingModulusT F (ClassNumber.cmMaximalReal F K) T) →* RayClassGroup (smoothingModulusT F K T) :=
  idealClassLift ((idealClass (smoothingModulusT F K T)).comp (MonoidHom.mk ⟨mapPrimeToExt F K T,
      Subtype.ext (by simp [mapPrimeToExt, Ideal.one_eq_top, Ideal.map_top])⟩ fun _ _ ↦ Subtype.ext (Ideal.map_mul _ _ _))) fun J hJ ↦ by
    obtain ⟨α, hα1, -, hspan⟩ := (idealClass_eq_one_iff_exists_generator J).mp hJ; rw [MonoidHom.comp_apply, idealClass_eq_one_iff_exists_generator]
    exact ⟨algebraMap _ _ α, by rw [← map_one (algebraMap (𝓞 (ClassNumber.cmMaximalReal F K)) (𝓞 K)), ← map_sub,
        ← map_rayIdealT_cmMaximalReal F K T]; exact Ideal.mem_map_of_mem _ hα1, fun _ hw ↦ by simp [smoothingModulusT] at hw, by
      change Ideal.map _ (J : Ideal (𝓞 (ClassNumber.cmMaximalReal F K))) = Ideal.span {_}; rw [hspan, Ideal.map_span, Set.image_singleton]⟩

omit [IsAbelianGalois F K] in
private lemma rayClassExt_idealClass (I : integralIdealsPrimeTo (smoothingModulusT F (ClassNumber.cmMaximalReal F K) T)) :
    rayClassExt F K T (idealClass _ I) = idealClass _ (mapPrimeToExt F K T I) := by rw [rayClassExt, idealClassLift_idealClass]; rfl

omit [IsAbelianGalois F K] in
private lemma finrank_cmMaximalReal_top : Module.finrank (ClassNumber.cmMaximalReal F K) K = 2 := by
  have hne : cmConjAut F K ≠ 1 := fun h ↦ NumberField.IsCMField.complexConj_ne_one K (AlgEquiv.ext fun x ↦ AlgEquiv.congr_fun h x)
  rw [ClassNumber.cmMaximalReal, IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers, orderOf_eq_prime_iff.mpr ⟨by rw [pow_two, cmConjAut_mul_self], hne⟩]

private lemma map_under_cmMaximalReal_eq_sq
    (hS_inert : ∀ v ∈ S, ∀ Q : Ideal (𝓞 K), Q.IsPrime → Q.LiesOver v.asIdeal →
      ∀ a : 𝓞 K, RingOfIntegers.mapRingEquiv (cmConjAut F K).toRingEquiv a - a ∈ Q)
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∈ S) {Q : HeightOneSpectrum (𝓞 K)} (hlo : Q.asIdeal.LiesOver v.asIdeal) :
    (Q.asIdeal.under (𝓞 (ClassNumber.cmMaximalReal F K))).map (algebraMap (𝓞 (ClassNumber.cmMaximalReal F K)) (𝓞 K)) = Q.asIdeal ^ 2 := by
  let Kplus := ClassNumber.cmMaximalReal F K; let Qplus := Q.asIdeal.under (𝓞 Kplus)
  have : IsGalois Kplus K := IsGalois.tower_top_of_isGalois F Kplus K; have : Qplus.IsPrime := Ideal.IsPrime.under (𝓞 Kplus) Q.asIdeal
  have : Qplus.LiesOver v.asIdeal := ⟨by rw [Ideal.under_under (A := 𝓞 F) (B := 𝓞 Kplus) (C := 𝓞 K), ← Ideal.over_def Q.asIdeal v.asIdeal]⟩
  have hQplus_ne : Qplus ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Qplus
  have : Q.asIdeal.LiesOver Qplus := ⟨rfl⟩; have : Qplus.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hQplus_ne
  have : Finite (𝓞 Kplus ⧸ Qplus) := Ring.HasFiniteQuotients.finiteQuotient hQplus_ne; have : Algebra.HasSeparableResidueFieldsAt (𝓞 Kplus) (𝓞 K) Qplus := inferInstance
  let cPlus : K ≃ₐ[Kplus] K := { (cmConjAut F K).toRingEquiv with commutes' := fun y ↦ y.2 ⟨cmConjAut F K, Subgroup.mem_zpowers _⟩ }
  have hc_ord : orderOf (⟨cPlus, Ideal.mem_inertia.mpr fun a ↦ hS_inert v hv Q.asIdeal Q.isPrime hlo a⟩ : Q.asIdeal.inertia (K ≃ₐ[Kplus] K)) = 2 :=
    orderOf_eq_prime_iff.mpr ⟨Subtype.ext (AlgEquiv.ext fun x ↦ by change cmConjAut F K (cmConjAut F K x) = x; rw [← AlgEquiv.mul_apply, cmConjAut_mul_self, AlgEquiv.one_apply]),
      fun h ↦ NumberField.IsCMField.complexConj_ne_one K (AlgEquiv.ext fun z ↦ AlgEquiv.congr_fun (congrArg Subtype.val h) z)⟩
  have hfund := Ideal.ncard_primesOver_mul_card_inertia_mul_finrank Qplus Q.asIdeal (G := K ≃ₐ[Kplus] K); rw [IsGalois.card_aut_eq_finrank, finrank_cmMaximalReal_top F K] at hfund
  have hr_pos : 0 < (Qplus.primesOver (𝓞 K)).ncard := (Set.ncard_pos (IsDedekindDomain.coe_primesOverFinset hQplus_ne (𝓞 K) ▸ (IsDedekindDomain.primesOverFinset Qplus (𝓞 K)).finite_toSet)).mpr ⟨Q.asIdeal, Q.isPrime, ⟨rfl⟩⟩
  have hf_pos : 0 < Q.asIdeal.inertiaDeg (𝓞 Kplus) := Ideal.inertiaDeg_pos Q.asIdeal (𝓞 Kplus)
  have hI_ge : 2 ≤ Nat.card (Q.asIdeal.inertia (K ≃ₐ[Kplus] K)) := Nat.le_of_dvd Nat.card_pos (hc_ord ▸ orderOf_dvd_natCard _)
  have hIf_ge : 2 ≤ Nat.card (Q.asIdeal.inertia (K ≃ₐ[Kplus] K)) * Q.asIdeal.inertiaDeg (𝓞 Kplus) := by nlinarith
  have hr1 : (Qplus.primesOver (𝓞 K)).ncard = 1 := (by nlinarith); have hI2 : Nat.card (Q.asIdeal.inertia (K ≃ₐ[Kplus] K)) = 2 := (by nlinarith)
  have hram : Q.asIdeal.ramificationIdx (𝓞 Kplus) = 2 := by rw [← Ideal.ramificationIdxIn_eq_ramificationIdx Qplus Q.asIdeal (K ≃ₐ[Kplus] K), ← Ideal.card_inertia_eq_ramificationIdxIn Qplus Q.asIdeal (G := K ≃ₐ[Kplus] K), hI2]
  have hset : (Qplus.primesOver (𝓞 K)).toFinset = {Q.asIdeal} := by
    obtain ⟨P, hP⟩ := Set.ncard_eq_one.mp hr1; have hmem : Q.asIdeal ∈ Qplus.primesOver (𝓞 K) := ⟨Q.isPrime, ⟨rfl⟩⟩; rw [hP, Set.mem_singleton_iff] at hmem; ext R; rw [Set.mem_toFinset, Finset.mem_singleton, hP, Set.mem_singleton_iff, hmem]
  rw [Ideal.map_algebraMap_eq_finsetProd_pow hQplus_ne]; change ∏ P ∈ (Qplus.primesOver (𝓞 K)).toFinset, _ = _; rw [hset, Finset.prod_singleton, hram]

omit [IsAbelianGalois F K] in
private lemma eq_one_of_mul_unit_eq {x y : 𝓞 K} {u : (𝓞 K)ˣ} (hT_cond1 : NoRootsOfUnityCongOne F K T)
    (hx_ne : x ≠ 0) (hx1 : x - 1 ∈ (smoothingModulusT F K T).finitePart) (hy1 : y - 1 ∈ (smoothingModulusT F K T).finitePart)
    (hxy : x * (u : 𝓞 K) = y) (hc : RingOfIntegers.mapRingEquiv (cmConjAut F K).toRingEquiv x = y) : u = 1 := by
  let cO := RingOfIntegers.mapRingEquiv (cmConjAut F K).toRingEquiv
  have hu_mem : u ∈ ClassNumber.smoothUnitsT F K T := by
    rw [ClassNumber.mem_smoothUnitsT_iff, show (u : 𝓞 K) - 1 = (y - 1) - (u : 𝓞 K) * (x - 1) by linear_combination hxy]
    exact (smoothingModulusT F K T).finitePart.sub_mem hy1 ((smoothingModulusT F K T).finitePart.mul_mem_left _ hx1)
  have hu_real : cO (u : 𝓞 K) = u := congrArg (fun v : (𝓞 K)ˣ ↦ (v : 𝓞 K)) ((NumberField.IsCMField.unitsComplexConj_eq_self_iff K u).mpr (ClassNumber.smoothUnitsT_le_realUnits F K T hT_cond1 hu_mem))
  have hu_sq : u ^ 2 = 1 := Units.ext (mul_left_cancel₀ hx_ne (calc x * ((u ^ 2 : (𝓞 K)ˣ) : 𝓞 K) = (x * (u : 𝓞 K)) * (u : 𝓞 K) := by push_cast; ring
    _ = cO x * cO (u : 𝓞 K) := by rw [hxy, hc, hu_real]
    _ = cO (cO x) := by rw [← map_mul, hxy, hc]
    _ = x * 1 := by rw [mul_one]; exact Subtype.ext (by change cmConjAut F K (cmConjAut F K (x : K)) = (x : K); rw [← AlgEquiv.mul_apply, cmConjAut_mul_self, AlgEquiv.one_apply])))
  have hbot : u ∈ ClassNumber.smoothUnitsT F K T ⊓ NumberField.Units.torsion K := ⟨hu_mem, (CommGroup.mem_torsion u).mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by norm_num, hu_sq⟩)⟩
  rwa [ClassNumber.smoothUnitsT_inf_torsion_eq_bot F K T hT_cond1, Subgroup.mem_bot] at hbot

omit [IsAbelianGalois F K] in
private lemma lift_to_cmMaximalReal {x : 𝓞 K} (hx : RingOfIntegers.mapRingEquiv (cmConjAut F K).toRingEquiv x = x) :
    ∃ x₀ : 𝓞 (ClassNumber.cmMaximalReal F K), algebraMap (𝓞 (ClassNumber.cmMaximalReal F K)) (𝓞 K) x₀ = x := by
  have hxK : cmConjAut F K (x : K) = (x : K) := congrArg Subtype.val hx
  have hx_mem : (x : K) ∈ ClassNumber.cmMaximalReal F K := by
    rw [ClassNumber.cmMaximalReal, IntermediateField.mem_fixedField_iff]; intro σ hσ; obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hσ
    have hpow : ∀ n : ℕ, (cmConjAut F K ^ n) (x : K) = (x : K) := fun n ↦ by induction n with | zero => rfl | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hxK]
    cases k with | ofNat n => simpa using hpow n | negSucc n => rw [zpow_negSucc, ← inv_pow, inv_eq_of_mul_eq_one_right (cmConjAut_mul_self F K)]; exact hpow (n + 1)
  refine ⟨⟨⟨(x : K), hx_mem⟩, (isIntegral_algebraMap_iff (A := ClassNumber.cmMaximalReal F K) (B := K)).mp x.2⟩, Subtype.ext rfl⟩

omit [IsAbelianGalois F K] in
private lemma rayClassExt_injective (hT_cond1 : NoRootsOfUnityCongOne F K T) : Function.Injective (rayClassExt F K T) := by
  rw [injective_iff_map_eq_one]; intro x hx
  let Kplus := ClassNumber.cmMaximalReal F K; let ι := algebraMap (𝓞 Kplus) (𝓞 K); let 𝔪P := smoothingModulusT F Kplus T; let 𝔪 := smoothingModulusT F K T
  obtain ⟨I, rfl⟩ := idealClass_surjective 𝔪P x; rw [rayClassExt_idealClass] at hx
  obtain ⟨α, hα1, -, hspan⟩ := (idealClass_eq_one_iff_exists_generator _).mp hx; change I.1.map ι = Ideal.span {α} at hspan
  let cO := RingOfIntegers.mapRingEquiv (cmConjAut F K).toRingEquiv
  have hc_span : Ideal.span {cO α} = Ideal.span {α} := by
    rw [show Ideal.span {cO α} = (Ideal.span {α}).map cO.toRingHom from by rw [Ideal.map_span, Set.image_singleton]; rfl, ← hspan, Ideal.map_map,
      show cO.toRingHom.comp ι = ι from RingHom.ext fun z ↦ Subtype.ext (z.1.2 ⟨cmConjAut F K, Subgroup.mem_zpowers _⟩), hspan]
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hc_span.symm
  have hαc1 : cO α - 1 ∈ 𝔪.finitePart := by rw [← map_one cO, ← map_sub, ← map_ringOfIntegers_smoothingModulusT T (cmConjAut F K)]; exact Ideal.mem_map_of_mem cO.toRingHom hα1
  have hα_ne : α ≠ 0 := fun h0 ↦ (Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp I.2)).1
    ((Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective (𝓞 Kplus) (𝓞 K))).mp (by rw [hspan, h0, Ideal.span_singleton_zero]))
  obtain ⟨α₀, hα₀⟩ := lift_to_cmMaximalReal F K (show cO α = α by rw [← hu, eq_one_of_mul_unit_eq F K T hT_cond1 hα_ne hα1 hαc1 hu rfl, Units.val_one, mul_one])
  exact (idealClass_eq_one_iff_exists_generator I).mpr ⟨α₀, by rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := 𝓞 K) 𝔪P.finitePart, Ideal.mem_comap, map_rayIdealT_cmMaximalReal F K T, map_sub, map_one, hα₀]; exact hα1,
    fun _ hw ↦ by simp [𝔪P, smoothingModulusT] at hw, by rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := 𝓞 K) (I : Ideal (𝓞 Kplus)), hspan, ← hα₀, ← Set.image_singleton, ← Ideal.map_span ι, Ideal.comap_map_eq_self_of_faithfullyFlat]⟩

private lemma exists_pow_mul_not_dvd {L : Type} [Field L] [NumberField L] (p : Ideal (𝓞 L)) (hp : p.IsMaximal) (hp0 : p ≠ ⊥) {A : Ideal (𝓞 L)} (hA : A ≠ ⊥) :
    ∃ k : ℕ, ∃ B : Ideal (𝓞 L), B ≠ ⊥ ∧ ¬ p ∣ B ∧ A = p ^ k * B := by
  obtain ⟨n, hn⟩ : ∃ n, Ideal.absNorm A = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    by_cases hdiv : p ∣ A
    · obtain ⟨A', hAA'⟩ := hdiv; have hA'0 : A' ≠ ⊥ := fun h0 ↦ hA (by simp [hAA', h0])
      have hnorm : Ideal.absNorm A' < n := by
        rw [← hn, hAA', map_mul]; exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hA'0))
          (by have h0 := mt Ideal.absNorm_eq_zero_iff.mp hp0; have h1 := mt Ideal.absNorm_eq_one_iff.mp hp.ne_top; omega)
      obtain ⟨k, B, hB0, hBnd, hA'B⟩ := ih _ hnorm hA'0 rfl; exact ⟨k + 1, B, hB0, hBnd, by rw [hAA', hA'B, pow_succ', mul_assoc]⟩
    · exact ⟨0, A, hA, hdiv, by simp⟩

private lemma pow_mul_eq_cancel {L : Type} [Field L] [NumberField L] (Q : HeightOneSpectrum (𝓞 L))
    {m n : ℕ} {X Y : Ideal (𝓞 L)} (hX : ¬ Q.asIdeal ∣ X) (hY : ¬ Q.asIdeal ∣ Y) (heq : Q.asIdeal ^ m * X = Q.asIdeal ^ n * Y) : m = n := by
  induction m generalizing n with
  | zero => cases n with | zero => rfl | succ n => exact absurd ⟨Q.asIdeal ^ n * Y, by simpa [pow_succ', mul_assoc] using heq⟩ hX
  | succ m ih =>
    cases n with
    | zero => exact absurd ⟨Q.asIdeal ^ m * X, by simpa [pow_succ', mul_assoc] using heq.symm⟩ hY
    | succ n => exact congrArg Nat.succ (ih (FractionalIdeal.coeIdeal_injective (K := L) (mul_left_cancel₀ (FractionalIdeal.coeIdeal_ne_zero.mpr Q.ne_bot)
        (by simpa only [FractionalIdeal.coeIdeal_mul, pow_succ', mul_assoc] using congrArg ((↑) : Ideal (𝓞 L) → FractionalIdeal (𝓞 L)⁰ L) heq))))

omit [IsAbelianGalois F K] in
private lemma map_prod_primes_cmConj (hS_inert : ∀ v ∈ S, ∀ Q : Ideal (𝓞 K), Q.IsPrime → Q.LiesOver v.asIdeal →
      ∀ a : 𝓞 K, RingOfIntegers.mapRingEquiv (cmConjAut F K).toRingEquiv a - a ∈ Q)
    (T' : Finset (HeightOneSpectrum (𝓞 K))) (hT'_sub : T' ⊆ ClassNumber.primesAboveFinset F K S) :
    (∏ P ∈ T', P.asIdeal).map (RingOfIntegers.mapRingEquiv (cmConjAut F K).toRingEquiv).toRingHom = ∏ P ∈ T', P.asIdeal := by
  classical
  let cO := RingOfIntegers.mapRingEquiv (cmConjAut F K).toRingEquiv
  have hcc : ∀ z : 𝓞 K, cO (cO z) = z := fun z ↦ Subtype.ext (by change cmConjAut F K (cmConjAut F K (z : K)) = (z : K); rw [← AlgEquiv.mul_apply, cmConjAut_mul_self, AlgEquiv.one_apply])
  induction T' using Finset.induction_on with
  | empty => simp [Ideal.one_eq_top, Ideal.map_top]
  | insert P s hPs ih =>
    obtain ⟨v, hv, hPlo⟩ := (ClassNumber.mem_primesAboveFinset_iff F K S P).mp (hT'_sub (Finset.mem_insert_self P s))
    have hP : P.asIdeal.map cO.toRingHom = P.asIdeal := le_antisymm (Ideal.map_le_iff_le_comap.mpr fun z hz ↦ by simpa using P.asIdeal.add_mem (hS_inert v hv P.asIdeal P.isPrime hPlo z) hz)
      fun z hz ↦ by have hsub := hS_inert v hv P.asIdeal P.isPrime hPlo (cO z); rw [hcc] at hsub; rw [← hcc z]; exact Ideal.mem_map_of_mem cO.toRingHom (by simpa using P.asIdeal.sub_mem hz hsub)
    rw [Finset.prod_insert hPs, Ideal.map_mul, hP, ih (Finset.Subset.trans (Finset.subset_insert P s) hT'_sub)]

private lemma not_mem_range_rayClassExt_of_nonempty (hT_cond1 : NoRootsOfUnityCongOne F K T)
    (hS_inert : ∀ v ∈ S, ∀ Q : Ideal (𝓞 K), Q.IsPrime → Q.LiesOver v.asIdeal →
      ∀ a : 𝓞 K, RingOfIntegers.mapRingEquiv (cmConjAut F K).toRingEquiv a - a ∈ Q)
    {T' : Finset (HeightOneSpectrum (𝓞 K))} (hT' : T'.Nonempty) (hT'_sub : T' ⊆ ClassNumber.primesAboveFinset F K S)
    (hI : (∏ P ∈ T', P.asIdeal) ∈ integralIdealsPrimeTo (smoothingModulusT F K T))
    (c : RayClassGroup (smoothingModulusT F (ClassNumber.cmMaximalReal F K) T)) :
    idealClass (smoothingModulusT F K T) ⟨∏ P ∈ T', P.asIdeal, hI⟩ ≠ rayClassExt F K T c := by
  classical
  intro heq
  let Kplus := ClassNumber.cmMaximalReal F K; let ι := algebraMap (𝓞 Kplus) (𝓞 K); let 𝔪P := smoothingModulusT F Kplus T; let 𝔪 := smoothingModulusT F K T
  obtain ⟨J, rfl⟩ := idealClass_surjective 𝔪P c; rw [rayClassExt_idealClass] at heq
  let I : integralIdealsPrimeTo 𝔪 := ⟨∏ P ∈ T', P.asIdeal, hI⟩; let J' : integralIdealsPrimeTo 𝔪 := mapPrimeToExt F K T J
  have hmul1 : rayClassMk 𝔪 (TauCeti.NumberFieldArithmetic.integralIdealsAwayHom K 𝔪.support I * (TauCeti.NumberFieldArithmetic.integralIdealsAwayHom K 𝔪.support J')⁻¹) = 1 := by
    rw [map_mul, map_inv, ← idealClass_apply, ← idealClass_apply, heq, mul_inv_cancel]
  obtain ⟨x, hx, hx_eq⟩ := mem_ray_iff.mp (rayClassMk_eq_one_iff.mp hmul1)
  obtain ⟨a, b, ha1, hb1, hb0, -, hab⟩ := hx.exists_sub_one_mem_and_ne_zero_and_isTotallyPositive_and_algebraMap_eq_mul
  have ha0 : a ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hab; exact mul_ne_zero ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr hb0) x.ne_zero hab.symm
  have hJ'_ne : (J'.1 : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr (Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp J'.2)).1
  have hIJ : Ideal.span {a} * J'.1 = Ideal.span {b} * I.1 := FractionalIdeal.coeIdeal_injective (K := K) (by
    have h1 : FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K a) = FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K b) * FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K) := by rw [← map_mul, hab]
    rw [← coe_toPrincipalIdeal, hx_eq, Subgroup.coe_mul, Units.val_mul, Subgroup.coe_inv, Units.val_inv_eq_inv_val, TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom, TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom] at h1
    dsimp only; rw [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.coeIdeal_span_singleton, h1, mul_assoc, mul_assoc (I.1 : FractionalIdeal (𝓞 K)⁰ K), inv_mul_cancel₀ hJ'_ne, mul_one])
  let cO := RingOfIntegers.mapRingEquiv (cmConjAut F K).toRingEquiv
  have hcc : ∀ z : 𝓞 K, cO (cO z) = z := fun z ↦ Subtype.ext (by change cmConjAut F K (cmConjAut F K (z : K)) = (z : K); rw [← AlgEquiv.mul_apply, cmConjAut_mul_self, AlgEquiv.one_apply])
  have hcJ : J'.1.map cO.toRingHom = J'.1 := by change (J.1.map ι).map cO.toRingHom = J.1.map ι; rw [Ideal.map_map, show cO.toRingHom.comp ι = ι from RingHom.ext fun z ↦ Subtype.ext (z.1.2 ⟨cmConjAut F K, Subgroup.mem_zpowers _⟩)]
  have hcIJ : Ideal.span {cO a} * J'.1 = Ideal.span {cO b} * I.1 := by have := congrArg (Ideal.map cO.toRingHom) hIJ; rwa [Ideal.map_mul, Ideal.map_mul, hcJ, map_prod_primes_cmConj F K S hS_inert T' hT'_sub, Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton] at this
  have hspan_eq : Ideal.span {a * cO b} = Ideal.span {b * cO a} := FractionalIdeal.coeIdeal_injective (K := K) (mul_right_cancel₀ hJ'_ne (by
    simpa only [FractionalIdeal.coeIdeal_mul] using congrArg ((↑) : Ideal (𝓞 K) → FractionalIdeal (𝓞 K)⁰ K) (calc
      Ideal.span {a * cO b} * J'.1 = Ideal.span {cO b} * (Ideal.span {a} * J'.1) := by rw [← mul_assoc, Ideal.span_singleton_mul_span_singleton, mul_comm (cO b) a]
      _ = Ideal.span {b} * (Ideal.span {cO b} * I.1) := by rw [hIJ]; ac_rfl
      _ = Ideal.span {b * cO a} * J'.1 := by rw [← hcIJ, ← mul_assoc, Ideal.span_singleton_mul_span_singleton])))
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan_eq.symm
  have hmul1' : ∀ p q : 𝓞 K, p - 1 ∈ 𝔪.finitePart → q - 1 ∈ 𝔪.finitePart → p * cO q - 1 ∈ 𝔪.finitePart := fun p q hp hq ↦ by
    rw [show p * cO q - 1 = (p - 1) * cO q + (cO q - 1) by ring]; exact 𝔪.finitePart.add_mem (𝔪.finitePart.mul_mem_right _ hp) (by rw [← map_one cO, ← map_sub, ← map_ringOfIntegers_smoothingModulusT T (cmConjAut F K)]; exact Ideal.mem_map_of_mem cO.toRingHom hq)
  have hc_rel : cO (b * cO a) = a * cO b := by rw [map_mul, hcc, mul_comm]
  have hca0 : cO a ≠ 0 := by simpa using cO.injective.ne ha0
  have hcb0 : cO b ≠ 0 := by simpa using cO.injective.ne hb0
  have hu1 := eq_one_of_mul_unit_eq F K T hT_cond1 (mul_ne_zero hb0 hca0) (hmul1' b a hb1 ha1) (hmul1' a b ha1 hb1) hu hc_rel
  have h_ab : a * cO b = b * cO a := by rw [← hu, hu1, Units.val_one, mul_one]
  obtain ⟨γ₀, hγ₀⟩ := lift_to_cmMaximalReal F K ((congrArg cO h_ab).trans hc_rel)
  obtain ⟨δ₀, hδ₀⟩ := lift_to_cmMaximalReal F K (show cO (b * cO b) = b * cO b by rw [map_mul, hcc, mul_comm])
  have hγ₀_ne : γ₀ ≠ 0 := fun h0 ↦ mul_ne_zero ha0 hcb0 (by rw [← hγ₀, h0, map_zero])
  have hδ₀_ne : δ₀ ≠ 0 := fun h0 ↦ mul_ne_zero hb0 hcb0 (by rw [← hδ₀, h0, map_zero])
  have hideal_eq : I.1 * (Ideal.span {δ₀}).map ι = (J.1 * Ideal.span {γ₀}).map ι := by
    rw [Ideal.map_mul, Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton, hδ₀, hγ₀]
    calc I.1 * Ideal.span {b * cO b} = (Ideal.span {b} * I.1) * Ideal.span {cO b} := by rw [← Ideal.span_singleton_mul_span_singleton]; ac_rfl
      _ = J'.1 * Ideal.span {a * cO b} := by rw [← hIJ, ← Ideal.span_singleton_mul_span_singleton]; ac_rfl
  obtain ⟨Q, hQT'⟩ := hT'; obtain ⟨v, hv, hQlo⟩ := (ClassNumber.mem_primesAboveFinset_iff F K S Q).mp (hT'_sub hQT')
  let Qplus := Q.asIdeal.under (𝓞 Kplus); have hQp : Qplus.IsPrime := Ideal.IsPrime.under (𝓞 Kplus) Q.asIdeal
  have : Qplus.LiesOver v.asIdeal := ⟨by rw [Ideal.under_under (A := 𝓞 F) (B := 𝓞 Kplus) (C := 𝓞 K), ← Ideal.over_def Q.asIdeal v.asIdeal]⟩
  have hQplus0 : Qplus ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Qplus
  obtain ⟨k₁, B₁, -, hB₁nd, hδ_eq⟩ := exists_pow_mul_not_dvd Qplus (Ideal.IsPrime.isMaximal hQp hQplus0) hQplus0 (Ideal.span_singleton_eq_bot.not.mpr hδ₀_ne)
  obtain ⟨k₂, B₂, -, hB₂nd, hJγ_eq⟩ := exists_pow_mul_not_dvd Qplus (Ideal.IsPrime.isMaximal hQp hQplus0) hQplus0 (mul_ne_zero (Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp J.2)).1 (Ideal.span_singleton_eq_bot.not.mpr hγ₀_ne))
  let R := ∏ P ∈ T'.erase Q, P.asIdeal
  have hR_ndvd : ¬ Q.asIdeal ∣ R := fun hdvd ↦ by obtain ⟨P, hP, hPle⟩ := Q.isPrime.prod_le.mp (Ideal.dvd_iff_le.mp hdvd); exact (Finset.mem_erase.mp hP).1 (HeightOneSpectrum.ext (P.isMaximal.eq_of_le Q.isPrime.ne_top hPle))
  have hBnd_map : ∀ B : Ideal (𝓞 Kplus), ¬ Qplus ∣ B → ¬ Q.asIdeal ∣ B.map ι := fun B hBnd h ↦ hBnd (Ideal.dvd_iff_le.mpr (Ideal.map_le_iff_le_comap.mp (Ideal.dvd_iff_le.mp h)))
  have hQpow : Qplus.map ι = Q.asIdeal ^ 2 := map_under_cmMaximalReal_eq_sq F K S hS_inert hv hQlo
  have hLHS : I.1 * (Ideal.span {δ₀}).map ι = Q.asIdeal ^ (1 + 2 * k₁) * (R * B₁.map ι) := by change (∏ P ∈ T', P.asIdeal) * _ = _; rw [(Finset.mul_prod_erase T' (fun P ↦ P.asIdeal) hQT').symm, hδ_eq, Ideal.map_mul, Ideal.map_pow, hQpow, ← pow_mul, pow_add, pow_one]; ring
  have heq_pow := pow_mul_eq_cancel Q (fun h ↦ (Q.prime.dvd_or_dvd h).elim hR_ndvd (hBnd_map B₁ hB₁nd)) (hBnd_map B₂ hB₂nd) (hLHS.symm.trans (hideal_eq.trans (by rw [hJγ_eq, Ideal.map_mul, Ideal.map_pow, hQpow, ← pow_mul])))
  omega

/-- Exact `S`-depletion subgroup ratio (Finding F-6): because every prime of `K⁺` above `S` has
ramification index `2` in `K / K⁺` and `U_{K,S,T} = U_{K⁺,S,T}`,
`#rayClassSubgroupS(K) = 2^{#S_K} * #rayClassSubgroupS(K⁺)`. -/
theorem card_rayClassSubgroupS_eq_two_pow_mul (hST : Disjoint S T)
    (hT_unram : ∀ v ∈ T, Algebra.IsUnramifiedIn (𝓞 K) v.asIdeal) (hT_cond1 : NoRootsOfUnityCongOne F K T)
    (hS_inert : ∀ v ∈ S, ∀ Q : Ideal (𝓞 K), Q.IsPrime → Q.LiesOver v.asIdeal →
      ∀ a : 𝓞 K, RingOfIntegers.mapRingEquiv (cmConjAut F K).toRingEquiv a - a ∈ Q) :
    Nat.card (rayClassSubgroupS F K S T) =
      2 ^ (Finset.card (ClassNumber.primesAboveFinset F K S)) * Nat.card (rayClassSubgroupS F (ClassNumber.cmMaximalReal F K) S T) := by
  classical
  let _ := ‹IsAbelianGalois F K›; have _ := hT_unram
  let Kplus := ClassNumber.cmMaximalReal F K; let 𝔪P := smoothingModulusT F Kplus T; let 𝔪 := smoothingModulusT F K T
  let S_K := ClassNumber.primesAboveFinset F K S; let A := rayClassSubgroupS F K S T; let B := rayClassSubgroupS F Kplus S T; let j := rayClassExt F K T
  have hmemA : ∀ w ∈ S_K, ∃ hw : w.asIdeal ∈ integralIdealsPrimeTo 𝔪, idealClass 𝔪 ⟨w.asIdeal, hw⟩ ∈ A := fun w hw ↦ by
    obtain ⟨v, hv, hlo⟩ := (ClassNumber.mem_primesAboveFinset_iff F K S w).mp hw
    have hp := mem_integralIdealsPrimeTo_of_liesOver F S T hST hv hlo; exact ⟨hp, Subgroup.subset_closure ⟨w, hp, ⟨v, hv, hlo⟩, rfl⟩⟩
  have hB_le : B.map j ≤ A := by
    dsimp only [A, B]; rw [Subgroup.map_le_iff_le_comap, rayClassSubgroupS, Subgroup.closure_le]
    rintro _ ⟨wplus, hwplus, ⟨v, hv, hlo⟩, rfl⟩; obtain ⟨⟨Q, hQp, hQlo⟩⟩ := (inferInstance : Nonempty (wplus.asIdeal.primesOver (𝓞 K)))
    let w : HeightOneSpectrum (𝓞 K) := ⟨Q, hQp, Ideal.ne_bot_of_liesOver_of_ne_bot wplus.ne_bot Q⟩
    have hw_lo : w.asIdeal.LiesOver v.asIdeal := Ideal.LiesOver.trans Q wplus.asIdeal v.asIdeal
    obtain ⟨hw_prime, hwA⟩ := hmemA w ((ClassNumber.mem_primesAboveFinset_iff F K S w).mpr ⟨v, hv, hw_lo⟩)
    rw [SetLike.mem_coe, Subgroup.mem_comap, rayClassExt_idealClass, show idealClass 𝔪 (mapPrimeToExt F K T ⟨wplus.asIdeal, hwplus⟩) = (idealClass 𝔪 ⟨w.asIdeal, hw_prime⟩) ^ 2 from by
      rw [← map_pow]; exact congrArg (idealClass 𝔪) (Subtype.ext (by simpa [mapPrimeToExt, Ideal.over_def Q wplus.asIdeal] using map_under_cmMaximalReal_eq_sq F K S hS_inert hv hw_lo))]
    exact (rayClassSubgroupS F K S T).pow_mem hwA 2
  let J : Subgroup A := (B.map j).subgroupOf A; have hlag := Subgroup.card_mul_index J
  rw [Subgroup.index_eq_card, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hB_le).toEquiv, Nat.card_congr (B.equivMapOfInjective j (rayClassExt_injective F K T hT_cond1)).symm.toEquiv, mul_comm] at hlag
  rw [← hlag]; congr 1
  let g : HeightOneSpectrum (𝓞 K) → A ⧸ J := fun w ↦ if hw : w ∈ S_K then QuotientGroup.mk ⟨idealClass 𝔪 ⟨w.asIdeal, (hmemA w hw).choose⟩, (hmemA w hw).choose_spec⟩ else 1
  have hg_sq : ∀ w : HeightOneSpectrum (𝓞 K), g w ^ 2 = 1 := fun w ↦ by
    by_cases hw : w ∈ S_K
    · simp only [g, dite_eq_left hw, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      obtain ⟨v, hv, hlo⟩ := (ClassNumber.mem_primesAboveFinset_iff F K S w).mp hw
      let wplus : HeightOneSpectrum (𝓞 Kplus) := ⟨w.asIdeal.under (𝓞 Kplus), Ideal.IsPrime.under (𝓞 Kplus) w.asIdeal, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot _⟩
      have hwplus_lo : wplus.asIdeal.LiesOver v.asIdeal := ⟨by rw [Ideal.under_under (A := 𝓞 F) (B := 𝓞 Kplus) (C := 𝓞 K) w.asIdeal, ← Ideal.over_def w.asIdeal v.asIdeal]⟩
      have hwplus_prime := mem_integralIdealsPrimeTo_of_liesOver F S T hST hv hwplus_lo
      refine Subgroup.mem_subgroupOf.mpr ⟨_, Subgroup.subset_closure ⟨wplus, hwplus_prime, ⟨v, hv, hwplus_lo⟩, rfl⟩, ?_⟩
      rw [rayClassExt_idealClass]; change idealClass 𝔪 (mapPrimeToExt F K T ⟨wplus.asIdeal, hwplus_prime⟩) = (idealClass 𝔪 ⟨w.asIdeal, (hmemA w hw).choose⟩) ^ 2
      rw [← map_pow]; exact congrArg (idealClass 𝔪) (Subtype.ext (by simpa [mapPrimeToExt] using map_under_cmMaximalReal_eq_sq F K S hS_inert hv hlo))
    · simp [g, dite_eq_right hw]
  have hprod_symmDiff : ∀ T₁ T₂ : Finset (HeightOneSpectrum (𝓞 K)), (∏ w ∈ T₁, g w) * (∏ w ∈ T₂, g w) = ∏ w ∈ symmDiff T₁ T₂, g w := fun T₁ T₂ ↦ by
    conv_lhs => lhs; rw [← Finset.sdiff_union_inter T₁ T₂, Finset.prod_union (Finset.disjoint_sdiff_inter T₁ T₂)]
    conv_lhs => rhs; rw [← Finset.sdiff_union_inter T₂ T₁, Finset.prod_union (Finset.disjoint_sdiff_inter T₂ T₁)]
    rw [Finset.inter_comm T₂ T₁, show (∏ w ∈ T₁ \ T₂, g w) * (∏ w ∈ T₁ ∩ T₂, g w) * ((∏ w ∈ T₂ \ T₁, g w) * (∏ w ∈ T₁ ∩ T₂, g w)) =
        (∏ w ∈ T₁ \ T₂, g w) * (∏ w ∈ T₂ \ T₁, g w) * (∏ w ∈ T₁ ∩ T₂, g w ^ 2) by rw [Finset.prod_pow, pow_two]; ac_rfl]
    simp_rw [hg_sq, Finset.prod_const_one, mul_one]; rw [Finset.symmDiff_def, Finset.prod_union disjoint_sdiff_sdiff]
  have hprod_sq : ∀ T' : Finset (HeightOneSpectrum (𝓞 K)), (∏ w ∈ T', g w) ^ 2 = 1 := fun T' ↦ by rw [← Finset.prod_pow]; simp [hg_sq]
  have hprod_mk : ∀ T' : Finset (HeightOneSpectrum (𝓞 K)), T' ⊆ S_K → ∃ (hI : (∏ w ∈ T', w.asIdeal) ∈ integralIdealsPrimeTo 𝔪)
      (hA : idealClass 𝔪 ⟨∏ w ∈ T', w.asIdeal, hI⟩ ∈ A), QuotientGroup.mk ⟨idealClass 𝔪 ⟨∏ w ∈ T', w.asIdeal, hI⟩, hA⟩ = ∏ w ∈ T', g w := by
    intro T'; induction T' using Finset.induction_on with
    | empty =>
      intro _; have hI0 : (∏ w ∈ (∅ : Finset (HeightOneSpectrum (𝓞 K))), w.asIdeal) ∈ integralIdealsPrimeTo 𝔪 := by simp only [Finset.prod_empty]; exact (integralIdealsPrimeTo 𝔪).one_mem
      have h0 : (⟨∏ w ∈ (∅ : Finset (HeightOneSpectrum (𝓞 K))), w.asIdeal, hI0⟩ : integralIdealsPrimeTo 𝔪) = 1 := Subtype.ext (by simp)
      have hA0 : idealClass 𝔪 ⟨∏ w ∈ (∅ : Finset (HeightOneSpectrum (𝓞 K))), w.asIdeal, hI0⟩ ∈ A := by rw [h0, map_one]; exact A.one_mem
      exact ⟨hI0, hA0, ((QuotientGroup.eq_one_iff (⟨idealClass 𝔪 ⟨∏ w ∈ (∅ : Finset (HeightOneSpectrum (𝓞 K))), w.asIdeal, hI0⟩, hA0⟩ : A)).mpr (by rw [show (⟨idealClass 𝔪 ⟨∏ w ∈ (∅ : Finset (HeightOneSpectrum (𝓞 K))), w.asIdeal, hI0⟩, hA0⟩ : A) = 1 from Subtype.ext (show idealClass 𝔪 ⟨∏ w ∈ (∅ : Finset (HeightOneSpectrum (𝓞 K))), w.asIdeal, hI0⟩ = 1 by rw [h0, map_one])]; exact J.one_mem)).trans (by simp)⟩
    | insert a s ha ih =>
      intro hsub; obtain ⟨hIs, hAs, hmks⟩ := ih (Finset.Subset.trans (Finset.subset_insert a s) hsub)
      have ha_mem := hsub (Finset.mem_insert_self a s); obtain ⟨hw_prime, hwA⟩ := hmemA a ha_mem
      have hI' : (∏ w ∈ insert a s, w.asIdeal) ∈ integralIdealsPrimeTo 𝔪 := by rw [Finset.prod_insert ha]; exact (integralIdealsPrimeTo 𝔪).mul_mem hw_prime hIs
      have h_ic : idealClass 𝔪 ⟨∏ w ∈ insert a s, w.asIdeal, hI'⟩ = idealClass 𝔪 ⟨a.asIdeal, hw_prime⟩ * idealClass 𝔪 ⟨∏ w ∈ s, w.asIdeal, hIs⟩ := by rw [← map_mul]; exact congrArg (idealClass 𝔪) (Subtype.ext (Finset.prod_insert ha))
      have hA' : idealClass 𝔪 ⟨∏ w ∈ insert a s, w.asIdeal, hI'⟩ ∈ A := by rw [h_ic]; exact A.mul_mem hwA hAs
      exact ⟨hI', hA', by rw [show (⟨idealClass 𝔪 ⟨∏ w ∈ insert a s, w.asIdeal, hI'⟩, hA'⟩ : A) = ⟨idealClass 𝔪 ⟨a.asIdeal, hw_prime⟩, hwA⟩ * ⟨idealClass 𝔪 ⟨∏ w ∈ s, w.asIdeal, hIs⟩, hAs⟩ from Subtype.ext h_ic, QuotientGroup.mk_mul, hmks, Finset.prod_insert ha]; congr 1; simp only [g, dite_eq_left ha_mem]⟩
  let φ : S_K.powerset → (A ⧸ J) := fun T' ↦ ∏ w ∈ T'.1, g w
  have hφ_bij : Function.Bijective φ := by
    refine ⟨fun ⟨T₁, hT₁⟩ ⟨T₂, hT₂⟩ heq ↦ ?_, fun y ↦ ?_⟩
    · by_contra hne
      have hne' : (symmDiff T₁ T₂).Nonempty := Finset.ne_empty_iff_nonempty.mp fun h0 ↦ hne (Subtype.ext (Finset.ext fun w ↦ by by_contra h; exact Finset.notMem_empty w (h0 ▸ Finset.mem_symmDiff.mpr (by tauto))))
      have hsub : symmDiff T₁ T₂ ⊆ S_K := fun w hw ↦ (Finset.mem_symmDiff.mp hw).elim (fun h ↦ Finset.mem_powerset.mp hT₁ h.1) (fun h ↦ Finset.mem_powerset.mp hT₂ h.1)
      obtain ⟨hI, _, hmk⟩ := hprod_mk (symmDiff T₁ T₂) hsub
      have hprod1 : ∏ w ∈ symmDiff T₁ T₂, g w = 1 := by dsimp only [φ] at heq; rw [← hprod_symmDiff, heq, ← pow_two, hprod_sq]
      rw [← hmk, QuotientGroup.eq_one_iff] at hprod1; obtain ⟨c, -, hc⟩ := Subgroup.mem_subgroupOf.mp hprod1; exact not_mem_range_rayClassExt_of_nonempty F K S T hT_cond1 hS_inert hne' hsub hI c hc.symm
    · obtain ⟨⟨z, hz⟩, rfl⟩ := QuotientGroup.mk_surjective y
      have hx_rep : ∀ z, z ∈ A → ∃ T' ⊆ S_K, ∀ hz : z ∈ A, QuotientGroup.mk ⟨z, hz⟩ = ∏ w ∈ T', g w := by
        intro z hz; dsimp only [A] at hz; rw [rayClassSubgroupS] at hz
        induction hz using Subgroup.closure_induction with
        | mem _ h => obtain ⟨w, _, hwS, rfl⟩ := h; have hw_mem : w ∈ S_K := (ClassNumber.mem_primesAboveFinset_iff F K S w).mpr hwS; exact ⟨{w}, Finset.singleton_subset_iff.mpr hw_mem, fun _ ↦ by simp only [Finset.prod_singleton, g, dite_eq_left hw_mem]; rfl⟩
        | one => exact ⟨∅, Finset.empty_subset _, fun _ ↦ ((QuotientGroup.eq_one_iff (⟨1, _⟩ : A)).mpr (Subgroup.one_mem J)).trans (by simp)⟩
        | mul x y hx hy ihx ihy =>
          obtain ⟨T₁, hT₁, h1⟩ := ihx; obtain ⟨T₂, hT₂, h2⟩ := ihy
          exact ⟨symmDiff T₁ T₂, fun w hw ↦ (Finset.mem_symmDiff.mp hw).elim (fun h ↦ hT₁ h.1) (fun h ↦ hT₂ h.1), fun hxy ↦ by rw [show (⟨x * y, hxy⟩ : A) = ⟨x, hx⟩ * ⟨y, hy⟩ from Subtype.ext rfl, QuotientGroup.mk_mul, h1 hx, h2 hy, hprod_symmDiff]⟩
        | inv x hx ihx => obtain ⟨T', hT', h1⟩ := ihx; exact ⟨T', hT', fun hxi ↦ by rw [show (⟨x⁻¹, hxi⟩ : A) = ⟨x, hx⟩⁻¹ from Subtype.ext rfl, QuotientGroup.mk_inv, h1 hx]; exact inv_eq_of_mul_eq_one_right (by rw [← pow_two, hprod_sq])⟩
      obtain ⟨T', hT', hTeq⟩ := hx_rep z hz; exact ⟨⟨T', Finset.mem_powerset.mpr hT'⟩, (hTeq hz).symm⟩
  rw [Nat.card_congr (Equiv.ofBijective φ hφ_bij).symm, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powerset]

private lemma padicValNat_two_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : padicValNat 2 (a * b) = padicValNat 2 a + padicValNat 2 b := by
  simp only [Nat.padicValNat_def, Nat.multiplicity_mul ha hb]

/-- **Exact `2`-part of the `(S, T)` class-number formula** (Finding F-6, BS2 Prop. 4.1 `L358–361`):
under `hS`, `hST`, `hT_unram`, `hT_cond1`, and `hS_inert`, the rational odd `L`-product `q` with
`(q : ℂ) = ∏_{α odd} L_{S,T}(α, 0)` is nonzero and satisfies
`v_2(q) - [K⁺ : ℚ] = (#S_K - 1) + v_2(#(Cl_S^T(K) / (1 + c_K) Cl_S^T(K)))`. -/
theorem padicValRat_two_prod_odd_smoothedLValueT_sub_finrank
    (hS : S.Nonempty) (hST : Disjoint S T) (hT_unram : ∀ v ∈ T, Algebra.IsUnramifiedIn (𝓞 K) v.asIdeal)
    (hT_cond1 : NoRootsOfUnityCongOne F K T)
    (hS_inert : ∀ v ∈ S, ∀ Q : Ideal (𝓞 K), Q.IsPrime → Q.LiesOver v.asIdeal →
      ∀ a : 𝓞 K, RingOfIntegers.mapRingEquiv (cmConjAut F K).toRingEquiv a - a ∈ Q)
    {q : ℚ} (hq : (q : ℂ) = ∏ α ∈ ClassNumber.oddGalChars F K, smoothedLValueT F K S T α) :
    q ≠ 0 ∧
      padicValRat 2 q - (Module.finrank ℚ (ClassNumber.cmMaximalReal F K) : ℤ) =
        ((Finset.card (ClassNumber.primesAboveFinset F K S) - 1 : ℕ) : ℤ) +
          (padicValNat 2 (Nat.card (RayClassGroupS F K S T ⧸
            (MonoidHom.id (RayClassGroupS F K S T) * rayClassAutS F K S T (cmConjAut F K)).range)) : ℤ) := by
  have hq_empty : (q : ℂ) = ∏ α ∈ ClassNumber.oddGalChars F K, smoothedLValueT F K ∅ T α := hq.trans (prod_odd_smoothedLValueT_eq_empty F K S T hS_inert)
  obtain ⟨q', hq', habs⟩ := ClassNumber.exists_rat_prod_odd_smoothedLValueT_empty F K T hT_unram hT_cond1
  obtain rfl : q = q' := Rat.cast_injective (hq_empty.trans hq'.symm)
  refine ⟨by have := Nat.card_pos (α := RayClassGroup (smoothingModulusT F K T)); have := Nat.card_pos (α := RayClassGroup (smoothingModulusT F (ClassNumber.cmMaximalReal F K) T)); rw [← abs_pos, habs]; positivity, ?_⟩
  have hv_empty := ClassNumber.padicValRat_two_of_prod_odd_smoothedLValueT_empty F K T hT_unram hT_cond1 hq_empty
  have hv_K : padicValNat 2 (Nat.card (RayClassGroup (smoothingModulusT F K T))) = padicValNat 2 (Nat.card (rayClassSubgroupS F K S T)) + padicValNat 2 (Nat.card (RayClassGroupS F K S T)) := by
    rw [← (rayClassSubgroupS F K S T).card_mul_index, Subgroup.index_eq_card, padicValNat_two_mul Nat.card_pos.ne' Nat.card_pos.ne']
  have hv_P : padicValNat 2 (Nat.card (RayClassGroup (smoothingModulusT F (ClassNumber.cmMaximalReal F K) T))) =
      padicValNat 2 (Nat.card (rayClassSubgroupS F (ClassNumber.cmMaximalReal F K) S T)) + padicValNat 2 (Nat.card (RayClassGroupS F (ClassNumber.cmMaximalReal F K) S T)) := by
    rw [← (rayClassSubgroupS F (ClassNumber.cmMaximalReal F K) S T).card_mul_index, Subgroup.index_eq_card, padicValNat_two_mul Nat.card_pos.ne' Nat.card_pos.ne']
  have hv_sub : padicValNat 2 (Nat.card (rayClassSubgroupS F K S T)) = Finset.card (ClassNumber.primesAboveFinset F K S) + padicValNat 2 (Nat.card (rayClassSubgroupS F (ClassNumber.cmMaximalReal F K) S T)) := by
    rw [card_rayClassSubgroupS_eq_two_pow_mul F K S T hST hT_unram hT_cond1 hS_inert, padicValNat_two_mul (pow_ne_zero _ (by norm_num)) Nat.card_pos.ne', Nat.padicValNat_def, Nat.multiplicity_prime_pow]
  have hv_norm : padicValNat 2 (Nat.card (RayClassGroupS F K S T ⧸ (MonoidHom.id (RayClassGroupS F K S T) * rayClassAutS F K S T (cmConjAut F K)).range)) +
      padicValNat 2 (Nat.card (RayClassGroupS F (ClassNumber.cmMaximalReal F K) S T)) = padicValNat 2 (Nat.card (RayClassGroupS F K S T)) := by
    rw [← padicValNat_two_mul Nat.card_pos.ne' Nat.card_pos.ne', card_rayClassS_quot_one_add_conj_mul F K S T hST hT_unram hT_cond1 hS_inert]
  have hS_K_pos : 1 ≤ Finset.card (ClassNumber.primesAboveFinset F K S) := by
    obtain ⟨v, hv⟩ := hS; obtain ⟨⟨Q, hQp, hQlo⟩⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 K)))
    exact Finset.card_pos.mpr ⟨⟨Q, hQp, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩, (ClassNumber.mem_primesAboveFinset_iff F K S _).mpr ⟨v, hv, hQlo⟩⟩
  have hdeg_pos : 1 ≤ Module.finrank ℚ (ClassNumber.cmMaximalReal F K) := Module.finrank_pos
  rw [hv_empty, hv_K, hv_P, hv_sub, ← hv_norm]; zify [hS_K_pos, hdeg_pos]; omega

end ClassNumberTwo

end Lib.BrumerStark.DyadicEq
