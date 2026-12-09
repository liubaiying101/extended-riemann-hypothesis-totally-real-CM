module

public import Lib.HilbertModularForms.Analytic.PolarizationData
import Mathlib.Tactic.Lemma

/-!
# Adelic Mod-2 Approximation and Even Cusp Predicate

Provides:
1. `exists_mem_sub_mem_two_mul_finiteAdelicIdeal`: fractional-ideal approximation modulo `2` inside
   `finiteAdelicIdeal J`, proved from `cardQuot_completedIdeal` and `1 ∈ J * J⁻¹`.
2. Local valuation helpers (`valued_le_of_mem_finiteAdelicIdeal`, `valued_idele_of_mk0`,
   `valued_two_eq`, `valued_col0_unit_of_lt_one`).
3. `IsEvenCuspMat P c γ`: 2-adically even cusp matrix predicate.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField TauCeti TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge

section AdelicApprox

variable {F : Type} [Field F] [NumberField F]

/-- `𝓞 F` surjects onto `integralAdeles (𝓞 F) F ⧸ completedIdeal F I` for any nonzero ideal `I`. -/
lemma exists_int_sub_mem_completedIdeal {I : Ideal (𝓞 F)} (hI : I ≠ ⊥)
    (a : integralAdeles (𝓞 F) F) :
    ∃ r : 𝓞 F, a - algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) r ∈ completedIdeal F I := by
  let f : (𝓞 F ⧸ I) → (integralAdeles (𝓞 F) F ⧸ completedIdeal F I) :=
    Ideal.Quotient.lift I
      ((Ideal.Quotient.mk (completedIdeal F I)).comp (algebraMap (𝓞 F) (integralAdeles (𝓞 F) F)))
      fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr ((algebraMap_mem_completedIdeal_iff hI).mpr hx)
  have hf_inj : Function.Injective f := by
    intro x y hxy
    obtain ⟨rx, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨ry, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine Ideal.Quotient.eq.mpr ?_
    have hsub : algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) (rx - ry) ∈ completedIdeal F I := by
      rw [map_sub]
      exact Ideal.Quotient.eq.mp hxy
    exact (algebraMap_mem_completedIdeal_iff hI).mp hsub
  have hcard : Nat.card (integralAdeles (𝓞 F) F ⧸ completedIdeal F I) = Nat.card (𝓞 F ⧸ I) :=
    cardQuot_completedIdeal F hI
  have hdom_ne : Nat.card (𝓞 F ⧸ I) ≠ 0 := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
    exact mt Ideal.absNorm_eq_zero_iff.mp hI
  have : Finite (𝓞 F ⧸ I) := Nat.finite_of_card_ne_zero hdom_ne
  have : Finite (integralAdeles (𝓞 F) F ⧸ completedIdeal F I) :=
    Nat.finite_of_card_ne_zero (hcard.symm ▸ hdom_ne)
  have hf_surj : Function.Surjective f :=
    ((Nat.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard.symm⟩).2
  obtain ⟨q, hq⟩ := hf_surj (Ideal.Quotient.mk (completedIdeal F I) a)
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact ⟨r, Ideal.Quotient.eq.mp hq.symm⟩

lemma two_ideal_ne_bot (F : Type) [Field F] [NumberField F] :
    Ideal.span {(2 : 𝓞 F)} ≠ ⊥ := by
  rw [Ne, Ideal.span_singleton_eq_bot]
  exact two_ne_zero

private lemma mem_two_mul_integralAdeles_of_completedIdeal
    {x : integralAdeles (𝓞 F) F} (hx : x ∈ completedIdeal F (Ideal.span {(2 : 𝓞 F)})) :
    (unitEmbedding (𝓞 F) F (Units.mk0 (2 : F) two_ne_zero)⁻¹ : 𝔸ᶠ[𝓞 F, F]) * (x : 𝔸ᶠ[𝓞 F, F]) ∈
      integralAdeles (𝓞 F) F := by
  let I₂ : (Ideal (𝓞 F))⁰ := ⟨Ideal.span {(2 : 𝓞 F)},
    mem_nonZeroDivisors_of_ne_zero (by rw [Ideal.zero_eq_bot]; exact two_ideal_ne_bot F)⟩
  have hfa : (x : 𝔸ᶠ[𝓞 F, F]) ∈ finiteAdelicIdeal (FractionalIdeal.mk0 F I₂) :=
    (coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal (two_ideal_ne_bot F) x).mpr hx
  have htf : toFractionalIdeal (unitEmbedding (𝓞 F) F (Units.mk0 (2 : F) two_ne_zero)) =
      FractionalIdeal.mk0 F I₂ := by
    apply Units.ext
    rw [toFractionalIdeal_unitEmbedding, coe_toPrincipalIdeal, FractionalIdeal.coe_mk0,
      FractionalIdeal.coeIdeal_span_singleton, map_ofNat]
    rfl
  simpa only [← map_inv] using (mem_finiteAdelicIdeal_iff _ htf).mp hfa

/-- Fractional-ideal approximation modulo `2`: for any `J : (FractionalIdeal (𝓞 F)⁰ F)ˣ` and any
`y ∈ finiteAdelicIdeal J`, there exists `b ∈ J` with `b - y ∈ finiteAdelicIdeal ((2) * J)`. -/
lemma exists_mem_sub_mem_two_mul_finiteAdelicIdeal
    (J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {y : 𝔸ᶠ[𝓞 F, F]} (hy : y ∈ finiteAdelicIdeal J) :
    ∃ b ∈ (J : FractionalIdeal (𝓞 F)⁰ F),
      algebraMap F 𝔸ᶠ[𝓞 F, F] b - y ∈
        finiteAdelicIdeal (toPrincipalIdeal (𝓞 F) F (Units.mk0 (2 : F) two_ne_zero) * J) := by
  have h1 : (1 : F) ∈ (J : FractionalIdeal (𝓞 F)⁰ F) *
      ((J⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [Units.val_inv_eq_inv_val, mul_inv_cancel₀ J.ne_zero]
    exact (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨1, map_one _⟩
  let u₂ : 𝔸ᶠ[𝓞 F, F]ˣ := unitEmbedding (𝓞 F) F (Units.mk0 (2 : F) two_ne_zero)
  let J₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
    toPrincipalIdeal (𝓞 F) F (Units.mk0 (2 : F) two_ne_zero) * J
  obtain ⟨tJ, htJ⟩ := toFractionalIdeal_surjective J
  have htf₂ : toFractionalIdeal (u₂ * tJ) = J₂ := by
    rw [map_mul, toFractionalIdeal_unitEmbedding, htJ]
  have hy_int : (((tJ⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * y) ∈ integralAdeles (𝓞 F) F :=
    (mem_finiteAdelicIdeal_iff tJ htJ).mp hy
  suffices hgen : ∀ z ∈ (J : FractionalIdeal (𝓞 F)⁰ F) *
      ((J⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F),
      ∃ b ∈ (J : FractionalIdeal (𝓞 F)⁰ F),
        algebraMap F 𝔸ᶠ[𝓞 F, F] b - y * algebraMap F 𝔸ᶠ[𝓞 F, F] z ∈ finiteAdelicIdeal J₂ by
    obtain ⟨b, hb, hsub⟩ := hgen 1 h1
    rw [map_one, mul_one] at hsub
    exact ⟨b, hb, hsub⟩
  intro z hz
  rw [← FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.coeToSubmodule_mul] at hz
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro g hg h hh
    have hg_int : (((tJ⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] g) ∈
        integralAdeles (𝓞 F) F :=
      (mem_finiteAdelicIdeal_iff tJ htJ).mp ((algebraMap_mem_finiteAdelicIdeal_iff J g).mpr hg)
    have hh_int : ((tJ : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] h) ∈ integralAdeles (𝓞 F) F := by
      have htJ_inv : toFractionalIdeal tJ⁻¹ = J⁻¹ := by rw [map_inv, htJ]
      simpa using (mem_finiteAdelicIdeal_iff tJ⁻¹ htJ_inv).mp
        ((algebraMap_mem_finiteAdelicIdeal_iff J⁻¹ h).mpr hh)
    have hyh_int : y * algebraMap F 𝔸ᶠ[𝓞 F, F] h ∈ integralAdeles (𝓞 F) F := by
      have hm := mul_mem hy_int hh_int
      have heq : (((tJ⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * y) *
          ((tJ : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] h) =
          y * algebraMap F 𝔸ᶠ[𝓞 F, F] h := by
        calc (((tJ⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * y) *
              ((tJ : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] h)
            = (((tJ⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * (tJ : 𝔸ᶠ[𝓞 F, F])) *
                (y * algebraMap F 𝔸ᶠ[𝓞 F, F] h) := by ring
          _ = y * algebraMap F 𝔸ᶠ[𝓞 F, F] h := by
              rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      rwa [heq] at hm
    obtain ⟨r, hr⟩ := exists_int_sub_mem_completedIdeal (two_ideal_ne_bot F) ⟨_, hyh_int⟩
    refine ⟨r • g, Submodule.smul_mem _ r hg, ?_⟩
    rw [mem_finiteAdelicIdeal_iff (u₂ * tJ) htf₂]
    have hdiff_int := mem_two_mul_integralAdeles_of_completedIdeal hr
    have hneg_int : -(((u₂⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) *
        (y * algebraMap F 𝔸ᶠ[𝓞 F, F] h - algebraMap F 𝔸ᶠ[𝓞 F, F] (r : F))) ∈
        integralAdeles (𝓞 F) F := by
      refine neg_mem ?_
      have hcoe : ((⟨y * algebraMap F 𝔸ᶠ[𝓞 F, F] h, hyh_int⟩ -
          algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) r : integralAdeles (𝓞 F) F) : 𝔸ᶠ[𝓞 F, F]) =
          y * algebraMap F 𝔸ᶠ[𝓞 F, F] h - algebraMap F 𝔸ᶠ[𝓞 F, F] (r : F) := by
        simp [← IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F]]; rfl
      rw [← hcoe, show (u₂⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) =
        unitEmbedding (𝓞 F) F (Units.mk0 (2 : F) two_ne_zero)⁻¹ from (map_inv _ _).symm]
      exact hdiff_int
    have hprod := mul_mem hneg_int hg_int
    have hrewrite :
        ((((u₂ * tJ)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) *
          (algebraMap F 𝔸ᶠ[𝓞 F, F] (r • g) - y * algebraMap F 𝔸ᶠ[𝓞 F, F] (g * h))) =
        (-(((u₂⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) *
            (y * algebraMap F 𝔸ᶠ[𝓞 F, F] h - algebraMap F 𝔸ᶠ[𝓞 F, F] (r : F)))) *
          (((tJ⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] g) := by
      rw [mul_inv_rev, Units.val_mul, Algebra.smul_def, map_mul, map_mul]
      change (((tJ⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * ((u₂⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F])) *
          (algebraMap F 𝔸ᶠ[𝓞 F, F] (r : F) * algebraMap F 𝔸ᶠ[𝓞 F, F] g -
            y * (algebraMap F 𝔸ᶠ[𝓞 F, F] g * algebraMap F 𝔸ᶠ[𝓞 F, F] h)) = _
      ring
    rwa [hrewrite]
  · rintro z₁ z₂ ⟨b₁, hb₁, h₁⟩ ⟨b₂, hb₂, h₂⟩
    refine ⟨b₁ + b₂, Submodule.add_mem _ hb₁ hb₂, ?_⟩
    rw [map_add, map_add, mul_add,
      show algebraMap F 𝔸ᶠ[𝓞 F, F] b₁ + algebraMap F 𝔸ᶠ[𝓞 F, F] b₂ -
          (y * algebraMap F 𝔸ᶠ[𝓞 F, F] z₁ + y * algebraMap F 𝔸ᶠ[𝓞 F, F] z₂) =
        (algebraMap F 𝔸ᶠ[𝓞 F, F] b₁ - y * algebraMap F 𝔸ᶠ[𝓞 F, F] z₁) +
          (algebraMap F 𝔸ᶠ[𝓞 F, F] b₂ - y * algebraMap F 𝔸ᶠ[𝓞 F, F] z₂) by ring]
    exact add_mem h₁ h₂

lemma valued_le_of_mem_finiteAdelicIdeal {J : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {t : 𝔸ᶠ[𝓞 F, F]ˣ} (ht : toFractionalIdeal t = J)
    {x : 𝔸ᶠ[𝓞 F, F]} (hx : x ∈ finiteAdelicIdeal J) (v : HeightOneSpectrum (𝓞 F)) :
    Valued.v (x v) ≤ Valued.v ((t : 𝔸ᶠ[𝓞 F, F]) v) := by
  have h1 := mem_integralAdeles.mp ((mem_finiteAdelicIdeal_iff t ht).mp hx) v
  rw [mem_adicCompletionIntegers, FiniteAdeleRing.mul_apply, map_mul,
    valued_coe_units_inv_apply] at h1
  have htv : Valued.v ((t : 𝔸ᶠ[𝓞 F, F]) v) ≠ 0 :=
    Valued.v.ne_zero_iff.mpr (coe_units_apply_ne_zero t v)
  calc Valued.v (x v)
      = Valued.v ((t : 𝔸ᶠ[𝓞 F, F]) v) * ((Valued.v ((t : 𝔸ᶠ[𝓞 F, F]) v))⁻¹ * Valued.v (x v)) := by
        rw [← mul_assoc, mul_inv_cancel₀ htv, one_mul]
    _ ≤ Valued.v ((t : 𝔸ᶠ[𝓞 F, F]) v) * 1 := mul_le_mul_of_nonneg_left h1 zero_le
    _ = Valued.v ((t : 𝔸ᶠ[𝓞 F, F]) v) := mul_one _

lemma mem_finiteAdelicIdeal_of_forall_valued_le {J : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {t : 𝔸ᶠ[𝓞 F, F]ˣ} (ht : toFractionalIdeal t = J) {x : 𝔸ᶠ[𝓞 F, F]}
    (hx : ∀ v : HeightOneSpectrum (𝓞 F), Valued.v (x v) ≤ Valued.v ((t : 𝔸ᶠ[𝓞 F, F]) v)) :
    x ∈ finiteAdelicIdeal J := by
  rw [mem_finiteAdelicIdeal_iff t ht, mem_integralAdeles]
  intro v
  rw [mem_adicCompletionIntegers, FiniteAdeleRing.mul_apply, map_mul, valued_coe_units_inv_apply]
  have htv : Valued.v ((t : 𝔸ᶠ[𝓞 F, F]) v) ≠ 0 :=
    Valued.v.ne_zero_iff.mpr (coe_units_apply_ne_zero t v)
  exact (mul_le_mul_of_nonneg_left (hx v) zero_le).trans_eq (inv_mul_cancel₀ htv)

lemma valued_idele_of_mk0 (I : (Ideal (𝓞 F))⁰) {t : 𝔸ᶠ[𝓞 F, F]ˣ}
    (ht : toFractionalIdeal t = FractionalIdeal.mk0 F I) (v : HeightOneSpectrum (𝓞 F)) :
    Valued.v ((t : 𝔸ᶠ[𝓞 F, F]) v) = WithZero.exp (-((narrowRayModulus I).exponent v : ℤ)) := by
  have hI0 : I.1 ≠ ⊥ := by rw [← Ideal.zero_eq_bot]; exact nonZeroDivisors.ne_zero I.2
  conv_lhs => rw [← WithZero.exp_log (Valued.v.ne_zero_iff.mpr (coe_units_apply_ne_zero t v))]
  rw [← neg_neg (WithZero.log _), ← adicOrd_def, ← count_coe_toFractionalIdeal t v, ht,
    FractionalIdeal.coe_mk0, Modulus.exponent_def, narrowRayModulus_finitePart,
    FractionalIdeal.count_coeIdeal _ _ hI0]

lemma valued_algebraMap_eq (x : F) (v : HeightOneSpectrum (𝓞 F)) :
    Valued.v (algebraMap F 𝔸ᶠ[𝓞 F, F] x v) = v.valuation F x := by
  rw [FiniteAdeleRing.algebraMap_apply]
  exact v.valuedAdicCompletion_eq_valuation' x

lemma valued_two_eq (v : HeightOneSpectrum (𝓞 F)) :
    Valued.v ((unitEmbedding (𝓞 F) F (Units.mk0 (2 : F) two_ne_zero) : 𝔸ᶠ[𝓞 F, F]) v) =
      v.valuation F (2 : F) :=
  valued_algebraMap_eq (2 : F) v

lemma valued_eq_one_of_add_lt_one {v : HeightOneSpectrum (𝓞 F)}
    {x y : v.adicCompletion F} (hx : Valued.v x = 1) (hy : Valued.v y < 1) :
    Valued.v (x + y) = 1 := by
  have hne : Valued.v x ≠ Valued.v y := by rw [hx]; exact hy.ne'
  rw [Valuation.map_add_of_distinct_val Valued.v hne, hx, max_eq_left hy.le]

lemma valued_col0_unit_of_lt_one {M : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    (hMint : ∀ i j, (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F)
    (hMdet : M.det ∈ integralUnits (𝓞 F) F) (v : HeightOneSpectrum (𝓞 F)) :
    (Valued.v (((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0) v) < 1 →
      Valued.v (((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0) v) = 1) ∧
    (Valued.v (((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0) v) < 1 →
      Valued.v (((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0) v) = 1) := by
  have hv_le (i j : Fin 2) : Valued.v (((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j) v) ≤ 1 :=
    (mem_adicCompletionIntegers (𝓞 F) F v).mp (mem_integralAdeles.mp (hMint i j) v)
  have hdet_one : Valued.v ((M.det : 𝔸ᶠ[𝓞 F, F]) v) = 1 := by
    have ⟨hd1, hd2⟩ := mem_integralUnits_iff_val_mem_and_inv_mem.mp hMdet
    have hle : Valued.v ((M.det : 𝔸ᶠ[𝓞 F, F]) v) ≤ 1 :=
      (mem_adicCompletionIntegers (𝓞 F) F v).mp (mem_integralAdeles.mp hd1 v)
    have hinv_le : (Valued.v ((M.det : 𝔸ᶠ[𝓞 F, F]) v))⁻¹ ≤ 1 := by
      have := (mem_adicCompletionIntegers (𝓞 F) F v).mp (mem_integralAdeles.mp hd2 v)
      rwa [valued_coe_units_inv_apply] at this
    have hne : Valued.v ((M.det : 𝔸ᶠ[𝓞 F, F]) v) ≠ 0 :=
      Valued.v.ne_zero_iff.mpr (coe_units_apply_ne_zero M.det v)
    refine le_antisymm hle ?_
    exact (mul_inv_cancel₀ hne).symm.trans_le
      ((mul_le_mul_of_nonneg_left hinv_le zero_le).trans_eq (mul_one _))
  have hdet_eq : (M.det : 𝔸ᶠ[𝓞 F, F]) v =
      ((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0) v *
        ((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1) v -
      ((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1) v *
        ((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0) v := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two,
      FiniteAdeleRing.sub_apply, FiniteAdeleRing.mul_apply, FiniteAdeleRing.mul_apply]
  constructor
  · intro h10
    have hprod_lt : Valued.v (((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1) v *
        ((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0) v) < 1 := by
      rw [map_mul]
      exact (mul_le_mul_of_nonneg_right (hv_le 0 1) zero_le).trans_lt (by rwa [one_mul])
    have h00_11 : Valued.v (((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0) v *
        ((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1) v) = 1 := by
      have heq : ((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0) v *
            ((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1) v =
          (M.det : 𝔸ᶠ[𝓞 F, F]) v +
            ((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1) v *
              ((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0) v := by
        rw [hdet_eq, sub_add_cancel]
      rw [heq]; exact valued_eq_one_of_add_lt_one hdet_one hprod_lt
    rw [map_mul] at h00_11
    exact le_antisymm (hv_le 0 0) (h00_11.symm.trans_le
      ((mul_le_mul_of_nonneg_left (hv_le 1 1) zero_le).trans_eq (mul_one _)))
  · intro h00
    have hprod_lt : Valued.v (((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0) v *
        ((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1) v) < 1 := by
      rw [map_mul]
      exact (mul_le_mul_of_nonneg_left (hv_le 1 1) zero_le).trans_lt (by rwa [mul_one])
    have h01_10 : Valued.v (((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1) v *
        ((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0) v) = 1 := by
      have heq : ((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1) v *
            ((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0) v =
          -(M.det : 𝔸ᶠ[𝓞 F, F]) v +
            ((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0) v *
              ((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1) v := by
        rw [hdet_eq]; ring
      rw [heq]
      exact valued_eq_one_of_add_lt_one (by rw [Valuation.map_neg, hdet_one]) hprod_lt
    rw [map_mul] at h01_10
    exact le_antisymm (hv_le 1 0) (h01_10.symm.trans_le
      ((mul_le_mul_of_nonneg_right (hv_le 0 1) zero_le).trans_eq (one_mul _)))

/-- A matrix `γ ∈ GL₂⁺(F)` is a 2-adically even cusp matrix at component `c` if in its adelic
factorization `diagEmb γ = componentRep P c * M * diagGL x₁ x₂` with `M ∈ GL₂(Ô)`, at every prime
`v ∣ 2` either `v(M 0 0) ≤ v(2)` or `v(M 1 0) ≤ v(2)`. -/
def IsEvenCuspMat (P : PolarizationData F) (c : NarrowClassGroup F) (γ : GL (Fin 2) F) : Prop :=
  γ ∈ GL2Plus F ∧
  ∃ (M : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (x₁ x₂ : 𝔸ᶠ[𝓞 F, F]ˣ),
    diagEmb γ = componentRep P c * M * diagGL x₁ x₂ ∧
    (∀ i j, (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F) ∧
    M.det ∈ integralUnits (𝓞 F) F ∧
    ∀ v : HeightOneSpectrum (𝓞 F), (2 : 𝓞 F) ∈ v.asIdeal →
      Valued.v (((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0) v) ≤ v.valuation F (2 : F) ∨
      Valued.v (((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0) v) ≤ v.valuation F (2 : F)

end AdelicApprox

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
