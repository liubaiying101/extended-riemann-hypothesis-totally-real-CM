module

public import Lib.HilbertModularForms.Eisenstein.Analytic.SignedCharMod
import Lib.Adelic.Adeles.Basic
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsChar
import Lib.HilbertModularForms.Eisenstein.Analytic.FracQuotCharHelpers
import Lib.HilbertModularForms.Eisenstein.Analytic.OrbitZetaConvergence
import Lib.HilbertModularForms.Eisenstein.Analytic.RayCharTateBridge
import Lib.HilbertModularForms.Eisenstein.Analytic.SignedCharAlgebra
import Lib.HilbertModularForms.Eisenstein.Analytic.WhittakerOrbitHelpers
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Hecke `L`-function identity for character-weighted `orbitZetaSum`

Links character-weighted sums of `orbitZetaSum` over wide ideal classes and `fracQuot` to
`rayCharLValue` (`orbitZetaSum_charWeighted_eq_rayCharLValue`) and re-exports
`OrbitZetaContinuation`.
-/

@[expose] public section
noncomputable section

open Complex Filter IsDedekindDomain NumberField TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private def zetaTerm (k : ℤ) (s : ℂ) (x : F) : ℂ :=
  ∏ w : InfinitePlace F, (realEmb w x : ℂ) ^ (-k) * ((|realEmb w x| ^ (2 : ℕ) : ℝ) : ℂ) ^ (-s)

private lemma neg_one_pow_zmod_val (k : ℤ) : (-1 : ℂ) ^ (k : ZMod 2).val = (-1 : ℂ) ^ k := by
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [ZMod.intCast_eq_zero_iff_even.mpr ⟨m, rfl⟩, ZMod.val_zero, pow_zero, show m + m = 2 * m by ring, zpow_mul, zpow_two]; norm_num
  · rw [ZMod.intCast_eq_one_iff_odd.mpr ⟨m, rfl⟩, ZMod.val_one, pow_one, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul, zpow_two]; norm_num

private lemma summand_eq_char_mul_absNorm {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (hsgn : ∀ w : {w : InfinitePlace F // w.IsReal}, charSign χ w = (k : ZMod 2))
    (𝔯 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {x : F} (hx0 : x ≠ 0) {𝔞 : (Ideal (𝓞 F))⁰}
    (h𝔞 : toPrincipalIdeal (𝓞 F) F (Units.mk0 x hx0) * 𝔯⁻¹ = FractionalIdeal.mk0 F 𝔞) (s : ℂ) :
    (((FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s) *
        evalSignedChar χ x 𝔯⁻¹ * zetaTerm k s x =
      charOnFracIdeal χ (FractionalIdeal.mk0 F 𝔞) * (Ideal.absNorm 𝔞.1 : ℂ) ^ (-((k : ℂ) + 2 * s)) := by
  classical
  have hsgn_eq : (∏ w : {w : InfinitePlace F // w.IsReal},
      if 0 < realEmb w.1 x then (1 : ℂ) else (-1 : ℂ) ^ (charSign χ w).val) =
      ∏ w : InfinitePlace F, if 0 < realEmb w x then (1 : ℂ) else (-1 : ℂ) ^ k :=
    Fintype.prod_equiv (Equiv.subtypeUnivEquiv NumberField.IsTotallyReal.isReal) _ _ fun w ↦ by
      simp only [Equiv.subtypeUnivEquiv_apply]; split_ifs <;> [rfl; rw [hsgn w, neg_one_pow_zmod_val]]
  have hzeta : (∏ w : InfinitePlace F, if 0 < realEmb w x then (1 : ℂ) else (-1 : ℂ) ^ k) * zetaTerm k s x =
      (((FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 F)⁰ x) : ℚ) : ℝ) : ℂ) ^ (-((k : ℂ) + 2 * s)) := by
    rw [zetaTerm, ← Finset.prod_mul_distrib]
    have hterm : ∀ w : InfinitePlace F, (if 0 < realEmb w x then (1 : ℂ) else (-1 : ℂ) ^ k) *
          ((realEmb w x : ℂ) ^ (-k) * ((|realEmb w x| ^ (2 : ℕ) : ℝ) : ℂ) ^ (-s)) = ((|realEmb w x| : ℝ) : ℂ) ^ (-((k : ℂ) + 2 * s)) := fun w ↦ by
      have hr0 : realEmb w x ≠ 0 := (map_ne_zero (realEmb w)).mpr hx0
      have ha_ne : ((|realEmb w x| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_pos.mpr hr0).ne'
      have hsq : ((|realEmb w x| ^ (2 : ℕ) : ℝ) : ℂ) ^ (-s) = ((|realEmb w x| : ℝ) : ℂ) ^ (-(2 * s)) := by
        rw [pow_two, Complex.ofReal_mul, Complex.ofReal_mul_cpow (abs_nonneg _), ← Complex.cpow_add _ _ ha_ne]; congr 1; ring
      have hsign_k : (if 0 < realEmb w x then (1 : ℂ) else (-1 : ℂ) ^ k) * (realEmb w x : ℂ) ^ (-k) = ((|realEmb w x| : ℝ) : ℂ) ^ (-(k : ℂ)) := by
        rcases lt_or_gt_of_ne hr0 with hlt | hgt
        · rw [ite_eq_right (not_lt.mpr hlt.le), show (realEmb w x : ℂ) = (-1 : ℂ) * ((|realEmb w x| : ℝ) : ℂ) by rw [abs_of_neg hlt]; push_cast; ring,
            mul_zpow, ← mul_assoc, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), add_neg_cancel, zpow_zero, one_mul, ← Complex.cpow_intCast, Int.cast_neg]
        · rw [ite_eq_left hgt, one_mul, abs_of_pos hgt, ← Complex.cpow_intCast, Int.cast_neg]
      rw [← mul_assoc, hsign_k, hsq, ← Complex.cpow_add _ _ ha_ne]; congr 1; ring
    simp_rw [hterm, prod_ofReal_cpow Finset.univ _ (fun _ _ ↦ abs_nonneg _), prod_abs_realEmb]
    congr 2; exact_mod_cast (absNorm_spanSingleton_eq x).symm
  have hnorm_eq : (Ideal.absNorm 𝔞.1 : ℝ) * ((FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) =
      (FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 F)⁰ x) : ℚ) := by
    have hval := congrArg (fun I : (FractionalIdeal (𝓞 F)⁰ F)ˣ ↦ FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F)) (congrArg (· * 𝔯) h𝔞)
    simp only [mul_assoc, inv_mul_cancel, mul_one, Units.val_mul, FractionalIdeal.coe_mk0, map_mul,
      FractionalIdeal.coeIdeal_absNorm, coe_toPrincipalIdeal, Units.val_mk0] at hval; exact_mod_cast hval.symm
  have hRpos : (0 : ℝ) < (FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) :=
    Rat.cast_pos.mpr (lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _) (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero 𝔯))))
  have hpow_mul : (((FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s) *
      (((FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 F)⁰ x) : ℚ) : ℝ) : ℂ) ^ (-((k : ℂ) + 2 * s)) =
      (Ideal.absNorm 𝔞.1 : ℂ) ^ (-((k : ℂ) + 2 * s)) := by
    rw [← hnorm_eq, Complex.ofReal_mul, Complex.ofReal_mul_cpow (Nat.cast_nonneg _), mul_left_comm,
      ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hRpos.ne'), add_neg_cancel, Complex.cpow_zero, mul_one]; simp
  rw [evalSignedChar, dite_eq_right hx0, hsgn_eq, h𝔞,
    show _ * ((∏ w : InfinitePlace F, if 0 < realEmb w x then (1 : ℂ) else (-1 : ℂ) ^ k) *
        charOnFracIdeal χ (FractionalIdeal.mk0 F 𝔞)) * zetaTerm k s x =
      charOnFracIdeal χ (FractionalIdeal.mk0 F 𝔞) * ((((FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s) *
        ((∏ w : InfinitePlace F, if 0 < realEmb w x then (1 : ℂ) else (-1 : ℂ) ^ k) * zetaTerm k s x)) by ring, hzeta, hpow_mul]

private lemma triple_sum_eq_index_mul_tsum_ideal {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (hsgn : ∀ w : {w : InfinitePlace F // w.IsReal}, charSign χ w = (k : ZMod 2))
    {U : Subgroup (𝓞 F)ˣ} (hU : U.FiniteIndex) (hUle : U ≤ eisUnits 𝔫 k)
    (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {s : ℂ} (hs : 1 < 2 * s.re + (k : ℝ)) :
    (∑ᶠ c : ClassGroup (𝓞 F), let 𝔯 := M * wideClassRep c
      (((FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s) *
        ∑ᶠ q : fracQuot 𝔯 (𝔯 * FractionalIdeal.mk0 F 𝔫),
          evalSignedChar χ (fracQuotRep q) 𝔯⁻¹ * orbitZetaSum k U (𝔯 * FractionalIdeal.mk0 F 𝔫) (fracQuotRep q) s) =
      (U.index : ℂ) * ∑' 𝔞 : Ideal (𝓞 F), if h𝔞 : 𝔞 ≠ ⊥ then
        charOnFracIdeal χ (FractionalIdeal.mk0 F ⟨𝔞, mem_nonZeroDivisors_of_ne_zero (by simpa [Ideal.zero_eq_bot] using h𝔞)⟩) *
          (Ideal.absNorm 𝔞 : ℂ) ^ (-((k : ℂ) + 2 * s)) else 0 := by
  let _ : MulAction U F := diagUnitActionF U; classical
  let Q := Quotient (MulAction.orbitRel U F)
  let 𝔯 : ClassGroup (𝓞 F) → (FractionalIdeal (𝓞 F)⁰ F)ˣ := fun c ↦ M * wideClassRep c
  let L : ClassGroup (𝓞 F) → (FractionalIdeal (𝓞 F)⁰ F)ˣ := fun c ↦ 𝔯 c * FractionalIdeal.mk0 F 𝔫
  have hLle : ∀ c, (L c : FractionalIdeal (𝓞 F)⁰ F) ≤ (𝔯 c : FractionalIdeal (𝓞 F)⁰ F) := fun c ↦ by
    rw [Units.val_mul]; exact (mul_le_mul_of_nonneg_left FractionalIdeal.coeIdeal_le_one (FractionalIdeal.zero_le _)).trans_eq (mul_one _)
  let : ∀ c, Fintype (fracQuot (𝔯 c) (L c)) := fun c ↦ @Fintype.ofFinite _ (finite_fracQuot (hLle c))
  let : Fintype (ClassGroup (𝓞 F)) := Fintype.ofFinite _
  let B := (c : ClassGroup (𝓞 F)) × fracQuot (𝔯 c) (L c); let : Fintype B := inferInstance
  have hsum_orb : ∀ (c : ClassGroup (𝓞 F)) (q : fracQuot (𝔯 c) (L c)), Summable fun orb : Q ↦
      if Quotient.out orb ≠ 0 ∧ Quotient.out orb - fracQuotRep q ∈ (L c : FractionalIdeal (𝓞 F)⁰ F) then zetaTerm k s (Quotient.out orb) else 0 := fun c q ↦
    Summable.of_norm <| (summable_norm_orbitZetaSum hU (fun ε hε ↦ (hUle hε).2) (L c) (fracQuotRep q) hs).congr fun orb ↦ by
      split_ifs
      · rw [zetaTerm, norm_prod]
      · simp
  let Fterm : B × Q → ℂ := fun p ↦
    if Quotient.out p.2 ≠ 0 ∧ Quotient.out p.2 - fracQuotRep p.1.2 ∈ (L p.1.1 : FractionalIdeal (𝓞 F)⁰ F) then
      (((FractionalIdeal.absNorm (𝔯 p.1.1 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s) *
        evalSignedChar χ (fracQuotRep p.1.2) (𝔯 p.1.1)⁻¹ * zetaTerm k s (Quotient.out p.2) else 0
  have hF_orb : ∀ b : B, Summable fun orb : Q ↦ Fterm (b, orb) := fun ⟨c, q⟩ ↦
    ((hsum_orb c q).mul_left ((((FractionalIdeal.absNorm (𝔯 c : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s) *
      evalSignedChar χ (fracQuotRep q) (𝔯 c)⁻¹)).congr fun orb ↦ by dsimp only [Fterm]; split_ifs <;> [ring; simp]
  have hF_prod : Summable Fterm := by
    refine Summable.of_norm ?_
    rw [show (fun p : B × Q ↦ ‖Fterm p‖) = fun p ↦ ∑ b : B, ({p : B × Q | p.1 = b}).indicator (fun p ↦ ‖Fterm (b, p.2)‖) p from
      funext fun p ↦ by rw [Finset.sum_eq_single p.1 (fun b _ hb ↦ Set.indicator_of_notMem (Ne.symm hb) _) (fun h ↦ absurd (Finset.mem_univ _) h), Set.indicator_of_mem rfl]]
    refine summable_sum fun b _ ↦ (summable_subtype_iff_indicator (s := {p : B × Q | p.1 = b})).mp
      ((Equiv.mk (fun orb ↦ ⟨(b, orb), rfl⟩) (fun p ↦ p.1.2) (fun _ ↦ rfl) (fun ⟨⟨_, _⟩, h⟩ ↦ Subtype.ext (Prod.ext h.symm rfl))).summable_iff.mp (hF_orb b).norm)
  have hLHS_eq : (∑ᶠ c : ClassGroup (𝓞 F), (((FractionalIdeal.absNorm (𝔯 c : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^
      ((k : ℂ) + 2 * s) * ∑ᶠ q : fracQuot (𝔯 c) (L c), evalSignedChar χ (fracQuotRep q) (𝔯 c)⁻¹ *
        orbitZetaSum k U (L c) (fracQuotRep q) s) = ∑' p : B × Q, Fterm p := by
    rw [finsum_eq_sum_of_fintype]
    have hsum_c : ∀ c : ClassGroup (𝓞 F), (((FractionalIdeal.absNorm (𝔯 c : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ ((k : ℂ) + 2 * s) *
          ∑ᶠ q : fracQuot (𝔯 c) (L c), evalSignedChar χ (fracQuotRep q) (𝔯 c)⁻¹ * orbitZetaSum k U (L c) (fracQuotRep q) s =
          ∑ q : fracQuot (𝔯 c) (L c), ∑' orb : Q, Fterm (⟨c, q⟩, orb) := fun c ↦ by
      rw [finsum_eq_sum_of_fintype, Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
      change _ * (_ * ∑' orb : Q, if Quotient.out orb ≠ 0 ∧ Quotient.out orb - fracQuotRep q ∈ (L c : FractionalIdeal (𝓞 F)⁰ F) then zetaTerm k s (Quotient.out orb) else 0) = _
      rw [← mul_assoc, ← (hsum_orb c q).tsum_mul_left]; exact tsum_congr fun orb ↦ by dsimp only [Fterm]; split_ifs <;> [ring; simp]
    rw [Finset.sum_congr rfl fun c _ ↦ hsum_c c, ← Fintype.sum_sigma (f := fun b : B ↦ ∑' orb : Q, Fterm (b, orb)), ← tsum_fintype (L := SummationFilter.unconditional B)]
    exact ((hF_prod.comp_injective (Equiv.sigmaEquivProd B Q).injective).tsum_sigma' (fun b ↦ hF_orb b)).symm.trans ((Equiv.sigmaEquivProd B Q).tsum_eq Fterm)
  have hwide_mk : ∀ c : ClassGroup (𝓞 F), ClassGroup.mk F (wideClassRep c) = c := fun c ↦ by
    rw [wideClassRep, ClassGroup.mk_mk0]; exact Classical.epsilon_spec (ClassGroup.mk0_surjective c)
  let c₀ : (Ideal (𝓞 F))⁰ → ClassGroup (𝓞 F) := fun 𝔞 ↦ (ClassGroup.mk F M)⁻¹ * (ClassGroup.mk0 𝔞)⁻¹
  have hprinc : ∀ 𝔞 : (Ideal (𝓞 F))⁰, ∃ x : F,
      (FractionalIdeal.mk0 F 𝔞 * 𝔯 (c₀ 𝔞) : FractionalIdeal (𝓞 F)⁰ F) = FractionalIdeal.spanSingleton (𝓞 F)⁰ x := fun 𝔞 ↦
    (FractionalIdeal.isPrincipal_iff _).mp ((ClassGroup.mk_eq_one_iff (R := 𝓞 F) (K := F) (I := FractionalIdeal.mk0 F 𝔞 * 𝔯 (c₀ 𝔞))).mp <| by
      rw [map_mul, ClassGroup.mk_mk0, map_mul, hwide_mk]; simp [c₀])
  let x₀ : (Ideal (𝓞 F))⁰ → F := fun 𝔞 ↦ (hprinc 𝔞).choose
  have hx₀ : ∀ 𝔞 : (Ideal (𝓞 F))⁰, (FractionalIdeal.mk0 F 𝔞 * 𝔯 (c₀ 𝔞) : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (x₀ 𝔞) := fun 𝔞 ↦ (hprinc 𝔞).choose_spec
  have hx₀_ne : ∀ 𝔞 : (Ideal (𝓞 F))⁰, x₀ 𝔞 ≠ 0 := fun 𝔞 h0 ↦
    Units.ne_zero (FractionalIdeal.mk0 F 𝔞 * 𝔯 (c₀ 𝔞)) (by have h := hx₀ 𝔞; rwa [h0, map_zero] at h)
  let S := {p : B × Q | Quotient.out p.2 ≠ 0 ∧ Quotient.out p.2 - fracQuotRep p.1.2 ∈ (L p.1.1 : FractionalIdeal (𝓞 F)⁰ F)}
  have hmem_R : ∀ {p : B × Q}, p ∈ S → Quotient.out p.2 ∈ (𝔯 p.1.1 : FractionalIdeal (𝓞 F)⁰ F) := fun {p} hp ↦ by
    simpa [fracQuotRep] using ((𝔯 p.1.1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).add_mem (Quotient.out p.1.2).2 (hLle p.1.1 hp.2)
  have htoIdeal_le1 : ∀ p : S, ((toPrincipalIdeal (𝓞 F) F (Units.mk0 (Quotient.out p.1.2) p.2.1) * (𝔯 p.1.1.1)⁻¹ :
      (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 := fun p ↦ by
    rw [Units.val_mul, coe_toPrincipalIdeal, Units.val_mk0, Units.val_inv_eq_inv_val]
    exact (mul_le_mul_of_nonneg_right (FractionalIdeal.spanSingleton_le_iff_mem.mpr (hmem_R p.2)) (FractionalIdeal.zero_le _)).trans_eq
      (by rw [← Units.val_inv_eq_inv_val, ← Units.val_mul, mul_inv_cancel, Units.val_one])
  let toIdeal : S → (Ideal (𝓞 F))⁰ := fun p ↦
    ⟨Classical.choose (FractionalIdeal.le_one_iff_exists_coeIdeal.mp (htoIdeal_le1 p)), mem_nonZeroDivisors_of_ne_zero fun hb ↦
      Units.ne_zero (toPrincipalIdeal (𝓞 F) F (Units.mk0 (Quotient.out p.1.2) p.2.1) * (𝔯 p.1.1.1)⁻¹)
        ((Classical.choose_spec (FractionalIdeal.le_one_iff_exists_coeIdeal.mp (htoIdeal_le1 p))).symm.trans (by rw [hb]; simp))⟩
  have htoIdeal_spec : ∀ p : S, toPrincipalIdeal (𝓞 F) F (Units.mk0 (Quotient.out p.1.2) p.2.1) * (𝔯 p.1.1.1)⁻¹ =
      FractionalIdeal.mk0 F (toIdeal p) := fun p ↦
    Units.ext ((Classical.choose_spec (FractionalIdeal.le_one_iff_exists_coeIdeal.mp (htoIdeal_le1 p))).symm.trans (FractionalIdeal.coe_mk0 F (toIdeal p)).symm)
  have hc_eq_c₀ : ∀ p : S, p.1.1.1 = c₀ (toIdeal p) := fun p ↦ by
    have hmk := congrArg (ClassGroup.mk F) (htoIdeal_spec p)
    rw [ClassGroup.mk_mk0, map_mul, map_inv, map_mul, hwide_mk,
      ClassGroup.mk_eq_one_iff.mpr ⟨Quotient.out p.1.2, by simp [coe_toPrincipalIdeal]⟩, one_mul] at hmk
    change p.1.1.1 = (ClassGroup.mk F M)⁻¹ * (ClassGroup.mk0 (toIdeal p))⁻¹; rw [← hmk, inv_inv, inv_mul_cancel_left]
  have hsp_eq : ∀ p : S, ∃ ε : (𝓞 F)ˣ, ((ε : 𝓞 F) : F) * x₀ (toIdeal p) = Quotient.out p.1.2 := fun p ↦ by
    have h2 := congrArg (fun I : (FractionalIdeal (𝓞 F)⁰ F)ˣ ↦ (I * 𝔯 p.1.1.1 : FractionalIdeal (𝓞 F)⁰ F)) (htoIdeal_spec p)
    rw [Units.val_mul, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one, coe_toPrincipalIdeal, Units.val_mk0] at h2
    have hx := hx₀ (toIdeal p); rw [← hc_eq_c₀ p] at hx
    obtain ⟨ε, hε⟩ := FractionalIdeal.spanSingleton_eq_spanSingleton.mp (hx.symm.trans h2.symm)
    exact ⟨ε, by simpa [Units.smul_def, Algebra.smul_def] using hε⟩
  have : Finite ((𝓞 F)ˣ ⧸ U) := @Subgroup.finite_quotient_of_finiteIndex _ _ U hU
  let : Fintype ((𝓞 F)ˣ ⧸ U) := Fintype.ofFinite _
  let toPair : S → (Ideal (𝓞 F))⁰ × ((𝓞 F)ˣ ⧸ U) := fun p ↦ (toIdeal p, QuotientGroup.mk (Classical.choose (hsp_eq p)))
  have hbij : Function.Bijective toPair := by
    refine ⟨fun ⟨⟨⟨c₁, q₁⟩, orb₁⟩, hp₁⟩ ⟨⟨⟨c₂, q₂⟩, orb₂⟩, hp₂⟩ heq ↦ ?_, fun ⟨𝔞, uq⟩ ↦ ?_⟩
    · let p₁ : S := ⟨⟨⟨c₁, q₁⟩, orb₁⟩, hp₁⟩; let p₂ : S := ⟨⟨⟨c₂, q₂⟩, orb₂⟩, hp₂⟩
      have ha : toIdeal p₁ = toIdeal p₂ := congrArg Prod.fst heq
      have hc : c₁ = c₂ := (hc_eq_c₀ p₁).trans (ha ▸ (hc_eq_c₀ p₂).symm)
      have hδ := U.inv_mem (QuotientGroup.eq.mp (congrArg Prod.snd heq))
      have hε₁ := Classical.choose_spec (hsp_eq p₁); have hε₂ := Classical.choose_spec (hsp_eq p₂)
      have horb : orb₁ = orb₂ := by
        rw [← Quotient.out_eq orb₁, ← Quotient.out_eq orb₂]; refine Quotient.sound ⟨⟨_, hδ⟩, ?_⟩
        change ((((Classical.choose (hsp_eq p₁))⁻¹ * Classical.choose (hsp_eq p₂))⁻¹ : (𝓞 F)ˣ) : F) * Quotient.out orb₂ = Quotient.out orb₁
        rw [mul_inv_rev, inv_inv, Units.val_mul, map_mul, mul_assoc]
        have h1 := congrArg (((Classical.choose (hsp_eq p₁) : (𝓞 F)ˣ) : F) * (((Classical.choose (hsp_eq p₂))⁻¹ : (𝓞 F)ˣ) : F) * ·) hε₂.symm
        have h2 : ((Classical.choose (hsp_eq p₁) : (𝓞 F)ˣ) : F) * (((Classical.choose (hsp_eq p₂))⁻¹ : (𝓞 F)ˣ) : F) *
            (((Classical.choose (hsp_eq p₂) : (𝓞 F)ˣ) : F) * x₀ (toIdeal p₂)) = ((Classical.choose (hsp_eq p₁) : (𝓞 F)ˣ) : F) * x₀ (toIdeal p₁) := by
          rw [mul_assoc ((Classical.choose (hsp_eq p₁) : (𝓞 F)ˣ) : F),
            ← mul_assoc (((Classical.choose (hsp_eq p₂))⁻¹ : (𝓞 F)ˣ) : F), ← map_mul, ← Units.val_mul, inv_mul_cancel,
            Units.val_one, map_one, one_mul]
          exact congrArg (((Classical.choose (hsp_eq p₁) : (𝓞 F)ˣ) : F) * ·) (congrArg x₀ ha.symm)
        exact (mul_left_comm _ _ _).trans ((mul_assoc _ _ _).symm.trans (h1.trans (h2.trans hε₁)))
      subst hc horb
      have hq : q₁ = q₂ := by
        rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]; change Submodule.Quotient.mk (Quotient.out q₁) = Submodule.Quotient.mk (Quotient.out q₂)
        rw [Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub]
        simpa [fracQuotRep] using ((L c₁ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).sub_mem hp₂.2 hp₁.2
      subst hq; rfl
    · obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective uq
      let y : F := ((u : 𝓞 F) : F) * x₀ 𝔞
      have hy0 : y ≠ 0 := mul_ne_zero (RingOfIntegers.coe_ne_zero_iff.mpr u.ne_zero) (hx₀_ne 𝔞)
      have hyR : y ∈ (𝔯 (c₀ 𝔞) : FractionalIdeal (𝓞 F)⁰ F) := by
        have hx_mem : x₀ 𝔞 ∈ (𝔯 (c₀ 𝔞) : FractionalIdeal (𝓞 F)⁰ F) := by
          rw [← FractionalIdeal.spanSingleton_le_iff_mem, ← hx₀ 𝔞, Units.val_mul]
          exact (mul_le_mul_of_nonneg_right FractionalIdeal.coeIdeal_le_one (FractionalIdeal.zero_le _)).trans_eq (one_mul _)
        simpa [y, Algebra.smul_def] using ((𝔯 (c₀ 𝔞) : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem (u : 𝓞 F) hx_mem
      let q : fracQuot (𝔯 (c₀ 𝔞)) (L (c₀ 𝔞)) := Submodule.Quotient.mk ⟨y, hyR⟩; let orb : Q := (⟦y⟧ : Q)
      have hq_diff : y - fracQuotRep q ∈ (L (c₀ 𝔞) : FractionalIdeal (𝓞 F)⁰ F) := by
        have hq : Submodule.Quotient.mk (Quotient.out q) = Submodule.Quotient.mk ⟨y, hyR⟩ := Quotient.out_eq q
        rw [Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub] at hq
        simpa [fracQuotRep] using ((L (c₀ 𝔞) : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).neg_mem hq
      let δ := (Quotient.exact (Quotient.out_eq orb)).choose
      have hδ : ((δ.1 : 𝓞 F) : F) * y = Quotient.out orb := (Quotient.exact (Quotient.out_eq orb)).choose_spec
      have horb0 : Quotient.out orb ≠ 0 := hδ ▸ mul_ne_zero (RingOfIntegers.coe_ne_zero_iff.mpr δ.1.ne_zero) hy0
      have horb_diff : Quotient.out orb - fracQuotRep q ∈ (L (c₀ 𝔞) : FractionalIdeal (𝓞 F)⁰ F) := by
        have hsub : Quotient.out orb - y ∈ (L (c₀ 𝔞) : FractionalIdeal (𝓞 F)⁰ F) := by
          rw [← hδ, show ((δ.1 : 𝓞 F) : F) * y - y = algebraMap (𝓞 F) F ((δ.1 : 𝓞 F) - 1) * y by push_cast; ring, mul_comm,
            Units.val_mul, FractionalIdeal.coe_mk0]
          exact FractionalIdeal.mul_mem_mul hyR ((FractionalIdeal.mem_coeIdeal _).mpr ⟨_, (hUle δ.2).1, rfl⟩)
        simpa using ((L (c₀ 𝔞) : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).add_mem hsub hq_diff
      let p : S := ⟨⟨⟨c₀ 𝔞, q⟩, orb⟩, horb0, horb_diff⟩
      have ha_eq : toIdeal p = 𝔞 := by
        have hsp : FractionalIdeal.spanSingleton (𝓞 F)⁰ (Quotient.out orb) = FractionalIdeal.spanSingleton (𝓞 F)⁰ (x₀ 𝔞) := by
          rw [← hδ, FractionalIdeal.spanSingleton_eq_spanSingleton]; refine ⟨(δ.1 * u)⁻¹, ?_⟩
          simp only [Units.smul_def, Algebra.smul_def, y, ← mul_assoc, ← map_mul, ← Units.val_mul]
          rw [mul_assoc (δ.1 * u)⁻¹ δ.1 u, inv_mul_cancel, Units.val_one, map_one, one_mul]
        have hval := congrArg (fun I : (FractionalIdeal (𝓞 F)⁰ F)ˣ ↦ (I : FractionalIdeal (𝓞 F)⁰ F))
          ((htoIdeal_spec p).symm.trans (Units.ext (by
            rw [Units.val_mul, coe_toPrincipalIdeal, Units.val_mk0, Units.val_inv_eq_inv_val, hsp, ← hx₀ 𝔞,
              mul_assoc, ← Units.val_inv_eq_inv_val, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]) :
            toPrincipalIdeal (𝓞 F) F (Units.mk0 (Quotient.out orb) horb0) * (𝔯 (c₀ 𝔞))⁻¹ = FractionalIdeal.mk0 F 𝔞))
        rw [FractionalIdeal.coe_mk0, FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_inj] at hval; exact Subtype.ext hval
      refine ⟨p, Prod.ext ha_eq ?_⟩
      have hε : ((Classical.choose (hsp_eq p) : (𝓞 F)ˣ) : F) * x₀ 𝔞 = Quotient.out orb := by rw [← ha_eq]; exact Classical.choose_spec (hsp_eq p)
      have heq_u : Classical.choose (hsp_eq p) = u * δ.1 := by
        ext1; apply IsFractionRing.injective (𝓞 F) F
        simpa [Units.val_mul, map_mul, mul_comm u] using mul_right_cancel₀ (hx₀_ne 𝔞) (hε.trans hδ.symm |>.trans (mul_assoc _ _ _).symm)
      change QuotientGroup.mk (Classical.choose (hsp_eq p)) = QuotientGroup.mk u
      rw [heq_u, QuotientGroup.eq, mul_inv_rev, inv_mul_cancel_right]; exact U.inv_mem δ.2
  let e : S ≃ (Ideal (𝓞 F))⁰ × ((𝓞 F)ˣ ⧸ U) := Equiv.ofBijective toPair hbij
  let g : (Ideal (𝓞 F))⁰ → ℂ := fun 𝔞 ↦ charOnFracIdeal χ (FractionalIdeal.mk0 F 𝔞) * (Ideal.absNorm 𝔞.1 : ℂ) ^ (-((k : ℂ) + 2 * s))
  have hF_congr : ∀ q : (Ideal (𝓞 F))⁰ × ((𝓞 F)ˣ ⧸ U), Fterm (e.symm q).1 = g q.1 := fun ⟨𝔞, uq⟩ ↦ by
    dsimp only [Fterm]; rw [ite_eq_left (c := Quotient.out (e.symm (𝔞, uq)).1.2 ≠ 0 ∧
      Quotient.out (e.symm (𝔞, uq)).1.2 - fracQuotRep (e.symm (𝔞, uq)).1.1.2 ∈ (L (e.symm (𝔞, uq)).1.1.1 : FractionalIdeal (𝓞 F)⁰ F)) (e.symm (𝔞, uq)).2,
      show evalSignedChar χ (fracQuotRep (e.symm (𝔞, uq)).1.1.2) (𝔯 (e.symm (𝔞, uq)).1.1.1)⁻¹ =
        evalSignedChar χ (Quotient.out (e.symm (𝔞, uq)).1.2) (𝔯 (e.symm (𝔞, uq)).1.1.1)⁻¹ from by
        simpa [fracQuotRep] using (evalSignedChar_add_mem χ (Quotient.out (e.symm (𝔞, uq)).1.1.2).2 (e.symm (𝔞, uq)).2.2).symm]
    exact (summand_eq_char_mul_absNorm χ hsgn (𝔯 (e.symm (𝔞, uq)).1.1.1) (e.symm (𝔞, uq)).2.1
      (htoIdeal_spec (e.symm (𝔞, uq))) s).trans (congrArg g (congrArg Prod.fst (e.apply_symm_apply (𝔞, uq))))
  have hg_sum : Summable (fun q : (Ideal (𝓞 F))⁰ × ((𝓞 F)ˣ ⧸ U) ↦ g q.1) :=
    (e.symm.summable_iff.mpr (hF_prod.comp_injective Subtype.coe_injective)).congr hF_congr
  have hS_eq : (∑' p : B × Q, Fterm p) = ∑' p : S, Fterm p.1 := (tsum_congr fun p ↦ by
    by_cases hp : p ∈ S <;> [exact (Set.indicator_of_mem hp Fterm).symm;
      (dsimp only [Fterm]; rw [Set.indicator_of_notMem hp, ite_eq_right (c := Quotient.out p.2 ≠ 0 ∧ Quotient.out p.2 - fracQuotRep p.1.2 ∈ (L p.1.1 : FractionalIdeal (𝓞 F)⁰ F)) hp])]).trans (tsum_subtype S Fterm).symm
  have hsum_pair : (∑' p : S, Fterm p.1) = (U.index : ℂ) * ∑' 𝔞 : (Ideal (𝓞 F))⁰, g 𝔞 := by
    rw [← e.symm.tsum_eq (fun p : S ↦ Fterm p.1), tsum_congr hF_congr,
      ← (Equiv.sigmaEquivProd (Ideal (𝓞 F))⁰ ((𝓞 F)ˣ ⧸ U)).tsum_eq (fun q ↦ g q.1)]
    change (∑' c : (_ : (Ideal (𝓞 F))⁰) × ((𝓞 F)ˣ ⧸ U), ((fun q ↦ g q.1) ∘ ⇑(Equiv.sigmaEquivProd (Ideal (𝓞 F))⁰ ((𝓞 F)ˣ ⧸ U))) c) = _
    rw [(hg_sum.comp_injective (Equiv.sigmaEquivProd _ _).injective).tsum_sigma' (fun 𝔞 ↦ hg_sum.comp_injective (Prod.mk_right_injective 𝔞))]
    simp_rw [Function.comp_apply, Equiv.sigmaEquivProd_apply, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card, ← Subgroup.index_eq_card]
    have hg1 : Summable g := by simpa [Function.comp_def] using hg_sum.comp_injective (Prod.mk_left_injective (QuotientGroup.mk 1))
    exact hg1.tsum_mul_left (U.index : ℂ)
  rw [hLHS_eq, hS_eq, hsum_pair]; congr 1
  let S₀ : Set (Ideal (𝓞 F)) := {𝔞 | 𝔞 ≠ ⊥}
  let e₀ : (Ideal (𝓞 F))⁰ ≃ S₀ := ⟨fun 𝔞 ↦ ⟨𝔞.1, show 𝔞.1 ≠ ⊥ by rw [← Ideal.zero_eq_bot]; exact nonZeroDivisors.ne_zero 𝔞.2⟩,
    fun 𝔞 ↦ ⟨𝔞.1, mem_nonZeroDivisors_of_ne_zero (by rw [Ideal.zero_eq_bot]; exact 𝔞.2)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let f₀ : Ideal (𝓞 F) → ℂ := fun 𝔞 ↦ if h𝔞 : 𝔞 ≠ ⊥ then
    charOnFracIdeal χ (FractionalIdeal.mk0 F ⟨𝔞, mem_nonZeroDivisors_of_ne_zero (by simpa [Ideal.zero_eq_bot] using h𝔞)⟩) *
      (Ideal.absNorm 𝔞 : ℂ) ^ (-((k : ℂ) + 2 * s)) else 0
  have hgf₀ : (∑' 𝔞 : (Ideal (𝓞 F))⁰, g 𝔞) = ∑' 𝔞 : (Ideal (𝓞 F))⁰, f₀ (e₀ 𝔞).1 :=
    tsum_congr fun 𝔞 ↦ by dsimp only [g, f₀]; rw [dite_eq_left (show (e₀ 𝔞).1 ≠ ⊥ by rw [← Ideal.zero_eq_bot]; exact nonZeroDivisors.ne_zero 𝔞.2)]; rfl
  rw [hgf₀.trans (e₀.tsum_eq (fun 𝔞 : S₀ ↦ f₀ 𝔞.1)), tsum_subtype S₀]
  exact tsum_congr fun 𝔞 ↦ by by_cases h𝔞 : 𝔞 ∈ S₀ <;> [rw [Set.indicator_of_mem h𝔞]; rw [Set.indicator_of_notMem h𝔞, dite_eq_right (show ¬(𝔞 ≠ ⊥) from h𝔞)]]

omit [NumberField.IsTotallyReal F] in
private lemma rayCharLValue_mul_prod_eq_tsum_ideal {𝔫 : (Ideal (𝓞 F))⁰}
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) {z : ℂ} (hz : 1 < z.re) :
    rayCharLValue χ z * (∏ v ∈ primesDivNotDiv 𝔫 (finiteConductor0 χ),
          ((1 : ℂ) - rayCharPrimEval χ v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-z))) =
      ∑' 𝔞 : Ideal (𝓞 F), if h𝔞 : 𝔞 ≠ ⊥ then
        charOnFracIdeal χ (FractionalIdeal.mk0 F ⟨𝔞, mem_nonZeroDivisors_of_ne_zero (by simpa [Ideal.zero_eq_bot] using h𝔞)⟩) *
          (Ideal.absNorm 𝔞 : ℂ) ^ (-z) else 0 := by
  classical
  set χa := toAlpoge χ; set 𝔟 := finiteConductor0 χ; set T := primesDivNotDiv 𝔫 𝔟
  have hcond : χa.conductor = 𝔟.1 := toAlpoge_conductor_eq χ
  have hchar_norm : ∀ g : NarrowRayClassGroup 𝔫, ‖(χ g : ℂ)‖ = 1 := fun g ↦ by
    obtain ⟨c, rfl⟩ := rayClassQuotient_surjective (narrowRayModulus 𝔫) g
    obtain ⟨n, hn, hpow⟩ := (HeckeCharacter.isFiniteOrder_iff _).mp (HeckeCharacter.isFiniteOrder_ofRayClassCharacter χ)
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hn.ne').mp (by rw [← norm_pow, ← HeckeCharacter.ofRayClassCharacter_apply, ← Units.val_pow_eq_pow_val, hpow c, Units.val_one, norm_one, one_pow])
  let g₂ : Ideal (𝓞 F) →* ℂ :=
    { toFun := fun I ↦ if hI : I ≠ ⊥ then
        charOnFracIdeal χ (FractionalIdeal.mk0 F ⟨I, mem_nonZeroDivisors_of_ne_zero (by simpa [Ideal.zero_eq_bot] using hI)⟩) * (Ideal.absNorm I : ℂ) ^ (-z) else 0
      map_one' := by
        have h1 : (1 : Ideal (𝓞 F)) ≠ ⊥ := by rw [Ideal.one_eq_top]; exact top_ne_bot
        have hmk1 : FractionalIdeal.mk0 F ⟨(1 : Ideal (𝓞 F)), mem_nonZeroDivisors_of_ne_zero (by simp)⟩ = 1 := Units.ext (by simp)
        have hmem : _ ∈ idealsPrimeTo (narrowRayModulus 𝔫) := hmk1 ▸ (idealsPrimeTo _).one_mem
        rw [dite_eq_left h1, charOnFracIdeal, dite_eq_left hmem, show (⟨_, hmem⟩ : idealsPrimeTo (narrowRayModulus 𝔫)) = 1 from Subtype.ext hmk1,
          map_one, map_one, Units.val_one, Ideal.one_eq_top, Ideal.absNorm_top, Nat.cast_one, Complex.one_cpow, mul_one]
      map_mul' := fun I J ↦ by
        by_cases hI : I = ⊥; · subst hI; simp
        by_cases hJ : J = ⊥; · subst hJ; simp
        have hIJ : I * J ≠ ⊥ := by simpa [Submodule.zero_eq_bot] using mul_ne_zero hI hJ
        let I₀ : (Ideal (𝓞 F))⁰ := ⟨I, mem_nonZeroDivisors_of_ne_zero (by simpa [Ideal.zero_eq_bot] using hI)⟩
        let J₀ : (Ideal (𝓞 F))⁰ := ⟨J, mem_nonZeroDivisors_of_ne_zero (by simpa [Ideal.zero_eq_bot] using hJ)⟩
        have hmul_mk : FractionalIdeal.mk0 F (I₀ * J₀) = FractionalIdeal.mk0 F I₀ * FractionalIdeal.mk0 F J₀ := Units.ext (by simp [I₀, J₀])
        have hmem_iff : FractionalIdeal.mk0 F (I₀ * J₀) ∈ idealsPrimeTo (narrowRayModulus 𝔫) ↔
            FractionalIdeal.mk0 F I₀ ∈ idealsPrimeTo (narrowRayModulus 𝔫) ∧ FractionalIdeal.mk0 F J₀ ∈ idealsPrimeTo (narrowRayModulus 𝔫) := by
          simp only [TauCeti.NumberFieldArithmetic.mem_idealsAway_iff, hmul_mk, Units.val_mul, FractionalIdeal.coe_mk0]
          have hc := fun v ↦ FractionalIdeal.count_mul F v (FractionalIdeal.coeIdeal_ne_zero.mpr hI) (FractionalIdeal.coeIdeal_ne_zero.mpr hJ)
          exact ⟨fun h ↦ ⟨fun v hv ↦ by dsimp only [I₀, J₀] at *; linarith [h v hv, hc v, FractionalIdeal.count_coeIdeal_nonneg F v I, FractionalIdeal.count_coeIdeal_nonneg F v J],
              fun v hv ↦ by dsimp only [I₀, J₀] at *; linarith [h v hv, hc v, FractionalIdeal.count_coeIdeal_nonneg F v I, FractionalIdeal.count_coeIdeal_nonneg F v J]⟩,
            fun ⟨ha, hb⟩ v hv ↦ by dsimp only [I₀, J₀] at *; rw [hc v, ha v hv, hb v hv, add_zero]⟩
        have hchar : charOnFracIdeal χ (FractionalIdeal.mk0 F (I₀ * J₀)) = charOnFracIdeal χ (FractionalIdeal.mk0 F I₀) * charOnFracIdeal χ (FractionalIdeal.mk0 F J₀) := by
          by_cases h1 : FractionalIdeal.mk0 F I₀ ∈ idealsPrimeTo (narrowRayModulus 𝔫) <;> by_cases h2 : FractionalIdeal.mk0 F J₀ ∈ idealsPrimeTo (narrowRayModulus 𝔫)
          · have h12 := hmem_iff.mpr ⟨h1, h2⟩; simp only [charOnFracIdeal, h1, h2, h12, ↓reduceDIte]
            rw [show rayClassMk (narrowRayModulus 𝔫) ⟨FractionalIdeal.mk0 F (I₀ * J₀), h12⟩ =
              rayClassMk (narrowRayModulus 𝔫) ⟨FractionalIdeal.mk0 F I₀, h1⟩ * rayClassMk (narrowRayModulus 𝔫) ⟨FractionalIdeal.mk0 F J₀, h2⟩ from
              by rw [← map_mul]; exact congrArg (rayClassMk _) (Subtype.ext hmul_mk), map_mul, Units.val_mul]
          all_goals simp only [charOnFracIdeal, h1, h2, show FractionalIdeal.mk0 F (I₀ * J₀) ∉ idealsPrimeTo (narrowRayModulus 𝔫) from fun h ↦ by have := hmem_iff.mp h; tauto, ↓reduceDIte, mul_zero, zero_mul]
        rw [dite_eq_left hIJ, dite_eq_left hI, dite_eq_left hJ, show (⟨I * J, _⟩ : (Ideal (𝓞 F))⁰) = I₀ * J₀ from rfl, hchar, map_mul, Nat.cast_mul, Complex.natCast_mul_cpow]; ring }
  have hg₂_sum : Summable fun I : Ideal (𝓞 F) ↦ ‖g₂ I‖ := by
    refine (GroundTheory.Global.summable_absNorm_rpow_inv hz).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun I ↦ ?_
    by_cases hI : I = ⊥
    · subst hI; simp only [g₂, MonoidHom.coe_mk, OneHom.coe_mk, ne_eq, not_true_eq_false, ↓reduceDIte, norm_zero]; exact inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · change ‖if h : I ≠ ⊥ then _ else 0‖ ≤ _
      rw [dite_eq_left hI, norm_mul, Complex.cpow_neg, norm_inv, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff]))]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (by unfold charOnFracIdeal; split_ifs <;> [exact (hchar_norm _).le; norm_num])
  have hp₂ := GroundTheory.Global.hasProd_euler g₂ hg₂_sum (by simp [g₂])
  have hp₁ := χa.LFunction_hasProd_all hz
  rw [← χa.continuedLFunction_eq hz, show χa.continuedLFunction z = rayCharLValue χ z from rfl] at hp₁
  simp_rw [show ∀ v : HeightOneSpectrum (𝓞 F), rayCharPrimEval χ v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-z) = χa.coeff v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-z) from
    fun v ↦ congrArg (· * (Ideal.absNorm v.asIdeal : ℂ) ^ (-z)) (New.Tower.alpogeCoeff_asIdeal_eq (rayCharToMathlibHecke χ) (rayCharToMathlibHecke_isFiniteOrder χ) v).symm]
  have hg2_dvd : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔫.1 → g₂ v.asIdeal = 0 := fun v hvN ↦ by
    have hnm : FractionalIdeal.mk0 F ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero (by simpa [Ideal.zero_eq_bot] using v.ne_bot)⟩ ∉ idealsPrimeTo (narrowRayModulus 𝔫) := fun hmem ↦
      absurd dvd_rfl ((FractionalIdeal.count_coeIdeal_eq_zero_iff v.ne_bot).mp (by simpa using TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mp hmem v ((Modulus.mem_support_iff _ v).mpr hvN)))
    change (if h : v.asIdeal ≠ ⊥ then _ else 0) = 0; rw [dite_eq_left v.ne_bot, charOnFracIdeal, dite_eq_right hnm, zero_mul]
  let f₁ : HeightOneSpectrum (𝓞 F) → ℂ := fun v ↦ (1 - χa.coeff v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-z))⁻¹
  let f₂ : HeightOneSpectrum (𝓞 F) → ℂ := fun v ↦ (1 - g₂ v.asIdeal)⁻¹; let P : ℂ := ∏ v ∈ T, (1 - χa.coeff v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-z))
  have hev : ∀ᶠ S : Finset (HeightOneSpectrum (𝓞 F)) in atTop, (∏ v ∈ S, f₁ v) * P = ∏ v ∈ S, f₂ v := by
    refine eventually_atTop.mpr ⟨T, fun S hTS ↦ ?_⟩
    have hf_eq : ∀ v ∉ T, f₁ v = f₂ v := fun v hvT ↦ by
      by_cases hvN : v.asIdeal ∣ 𝔫.1
      · have hvb : v.asIdeal ∣ 𝔟.1 := by_contra fun hnb ↦ hvT (Finset.mem_sdiff.mpr ⟨(Modulus.mem_support_iff (narrowRayModulus 𝔫) v).mpr hvN, fun hmem ↦ hnb ((Modulus.mem_support_iff (narrowRayModulus 𝔟) v).mp hmem)⟩)
        simp [f₁, f₂, χa.coeff_asIdeal_of_dvd (hcond ▸ hvb), hg2_dvd v hvN]
      · have h1 : χa.coeff v.asIdeal = charOnIdeal χ v.asIdeal :=
          (New.Tower.alpogeCoeff_asIdeal_eq (rayCharToMathlibHecke χ) (rayCharToMathlibHecke_isFiniteOrder χ) v).trans (rayCharPrimEval_eq_charOnIdeal χ hvN)
        have hmem : FractionalIdeal.mk0 F ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero (by simpa [Ideal.zero_eq_bot] using v.ne_bot)⟩ ∈ idealsPrimeTo (narrowRayModulus 𝔫) :=
          TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mpr fun w hw ↦ by
            rw [FractionalIdeal.coe_mk0]; exact (FractionalIdeal.count_coeIdeal_eq_zero_iff v.ne_bot).mpr fun hd ↦ hvN (GroundTheory.Global.heightOneSpectrum_eq_of_dvd hd ▸ ((Modulus.mem_support_iff _ w).mp hw))
        have h2 : charOnIdeal χ v.asIdeal = charOnFracIdeal χ (FractionalIdeal.mk0 F ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero (by simpa [Ideal.zero_eq_bot] using v.ne_bot)⟩) := by
          simp only [charOnIdeal, charOnFracIdeal, hmem, show v.asIdeal ∈ integralIdealsPrimeTo (narrowRayModulus 𝔫) from
            TauCeti.NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mpr (Ideal.isPrimeTo_asIdeal_iff.mpr fun hm ↦ hvN ((Modulus.mem_support_iff _ v).mp hm)), ↓reduceDIte]
          congr 2; exact (idealClass_apply _ _).trans (congrArg (rayClassMk _) (Subtype.ext (Units.ext (by rw [TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom]; rfl))))
        have hg2 : g₂ v.asIdeal = charOnIdeal χ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-z) := by change (if h : v.asIdeal ≠ ⊥ then _ else 0) = _; rw [dite_eq_left v.ne_bot, h2]
        simp [f₁, f₂, hg2, h1]
    have hT_one : ∀ v ∈ T, f₁ v * (1 - χa.coeff v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-z)) = f₂ v := fun v hvT ↦ by
      have hlt := GroundTheory.Global.norm_lt_one_of_summable (χa.coeffTerm z) (χa.summable_norm_coeffTerm hz) v
      have hne : 1 - χa.coeff v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-z) ≠ 0 := sub_ne_zero.mpr fun h ↦ by
        rw [GroundTheory.Global.HeckeCharacter.coeffTerm_apply, div_eq_mul_inv, ← Complex.cpow_neg, ← h, norm_one] at hlt; exact lt_irrefl 1 hlt
      rw [show f₁ v * (1 - χa.coeff v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-z)) = 1 from inv_mul_cancel₀ hne,
        show f₂ v = 1 from by simp [f₂, hg2_dvd v ((Modulus.mem_support_iff _ v).mp (Finset.mem_sdiff.mp hvT).1)]]
    rw [← Finset.prod_sdiff hTS, mul_assoc, ← Finset.prod_mul_distrib, Finset.prod_congr rfl (fun v hv ↦ hf_eq v (Finset.mem_sdiff.mp hv).2), Finset.prod_congr rfl hT_one, Finset.prod_sdiff hTS]
  exact tendsto_nhds_unique ((hp₁.mul_const P).congr' hev) hp₂

/-- Character-weighted sum of `orbitZetaSum` over wide ideal classes and `fracQuot` evaluates to
`[𝓞_Fˣ : U] * L_𝔫(χ, k + 2s)` for `Re(2s + k) > 1`. -/
theorem orbitZetaSum_charWeighted_eq_rayCharLValue {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (hsgn : ∀ w : {w : InfinitePlace F // w.IsReal}, charSign χ w = (k : ZMod 2))
    {U : Subgroup (𝓞 F)ˣ} (hU : U.FiniteIndex) (hUle : U ≤ eisUnits 𝔫 k)
    (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {s : ℂ} (hs : 1 < 2 * s.re + (k : ℝ)) :
    (∑ᶠ c : ClassGroup (𝓞 F),
      let 𝔯 := M * wideClassRep c
      (((FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^
          ((k : ℂ) + 2 * s) *
        ∑ᶠ q : fracQuot 𝔯 (𝔯 * FractionalIdeal.mk0 F 𝔫),
          evalSignedChar χ (fracQuotRep q) 𝔯⁻¹ *
            orbitZetaSum k U (𝔯 * FractionalIdeal.mk0 F 𝔫) (fracQuotRep q) s) =
      (U.index : ℂ) * rayCharLValue χ ((k : ℂ) + 2 * s) *
        ∏ v ∈ primesDivNotDiv 𝔫 (finiteConductor0 χ),
          ((1 : ℂ) - rayCharPrimEval χ v *
            (Ideal.absNorm v.asIdeal : ℂ) ^ (-((k : ℂ) + 2 * s))) := by
  rw [triple_sum_eq_index_mul_tsum_ideal χ hsgn hU hUle M hs,
    ← rayCharLValue_mul_prod_eq_tsum_ideal χ (by simpa [add_comm] using hs : 1 < ((k : ℂ) + 2 * s).re), mul_assoc]

end Lib.HilbertModularForms