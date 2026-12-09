module

public import Lib.HilbertGalois.Quaternion.SplitQuadExtensionBase
import Lib.Adelic.Hecke.ClassSums
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP01
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Residue-field norm surjectivity for inert quadratic extensions
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCNN

variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

lemma v_two_eq_one_of_inert {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w) :
    Valued.v (2 : New.LocField (w.below F)) = 1 := by
  let v := w.below F
  let ι : New.LocField v →+* New.LocField w :=
    New.locMap (algebraMap F (quadExtField F d)) rfl
  let σ : New.LocField w →+* New.LocField w := New.locMap (quadExtGalAut F d).toRingHom hwσ
  have h2le : Valued.v (2 : New.LocField v) ≤ 1 := by
    rw [← one_add_one_eq_two]
    exact (Valuation.map_add _ 1 1).trans (max_le (by simp) (by simp))
  refine le_antisymm h2le (not_lt.mp fun h2_lt ↦ ?_)
  have h2_pos : 0 < Valued.v (2 : New.LocField v) :=
    pos_iff_ne_zero.mpr (Valued.v.zero_iff.not.mpr (by norm_num))
  have hd_eq : (d : New.LocField v) = 1 + 8 * ((d / 8 : ℕ) : New.LocField v) := by
    have hnat : d = 1 + 8 * (d / 8) := by omega
    exact_mod_cast hnat
  have hdiff : Valued.v ((1 : New.LocField v) ^ 2 - (d : New.LocField v)) < Valued.v (4 : New.LocField v) := by
    rw [one_pow, hd_eq, show (1 : New.LocField v) - (1 + 8 * ((d / 8 : ℕ) : New.LocField v)) =
      -(8 * ((d / 8 : ℕ) : New.LocField v)) by ring, Valuation.map_neg, map_mul,
      show (8 : New.LocField v) = 2 ^ 3 by norm_num, show (4 : New.LocField v) = 2 ^ 2 by norm_num,
      map_pow, map_pow]
    have hq_le : Valued.v (((d / 8 : ℕ) : New.LocField v)) ≤ 1 := by
      rw [show ((d / 8 : ℕ) : New.LocField v) = algebraMap F (New.LocField v) (((d / 8 : ℕ) : 𝓞 F) : F) by
          rw [show (((d / 8 : ℕ) : 𝓞 F) : F) = ((d / 8 : ℕ) : F) from map_natCast _ _, map_natCast],
        New.v_algebraMap_eq_intValuation]
      exact v.intValuation_le_one _
    calc Valued.v (2 : New.LocField v) ^ 3 * Valued.v (((d / 8 : ℕ) : New.LocField v))
        ≤ Valued.v (2 : New.LocField v) ^ 3 * 1 := mul_le_mul_of_nonneg_left hq_le zero_le
      _ = Valued.v (2 : New.LocField v) ^ 2 * Valued.v (2 : New.LocField v) := by rw [mul_one, pow_succ]
      _ < Valued.v (2 : New.LocField v) ^ 2 * 1 := mul_lt_mul_of_pos_left h2_lt (pow_pos h2_pos 2)
      _ = Valued.v (2 : New.LocField v) ^ 2 := mul_one _
  obtain ⟨r, hr_sq, _⟩ := QBCR.hensel_sq_locField v (by simp) hdiff
  let rE : New.LocField w := algebraMap (quadExtField F d) (New.LocField w) (quadExtSqrtMem F d)
  have hsqrt_sq : rE ^ 2 = (ι r) ^ 2 := by
    have hmem_sq : (quadExtSqrtMem F d) ^ 2 = (d : quadExtField F d) :=
      Subtype.ext (Rational.realQuadSqrt_sq d)
    rw [← map_pow, hmem_sq, ← map_pow, hr_sq, map_natCast, map_natCast]
  have hmem : rE ∈ Set.range ι := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsqrt_sq with h | h
    · exact ⟨r, h.symm⟩
    · exact ⟨-r, by rw [map_neg, h]⟩
  have hfix : σ rE = rE := (QBCI.fixedPoints_locSigma F hd h2 hσ hwσ rE).mpr hmem
  have hanti : σ rE = -rE := by
    change σ (algebraMap (quadExtField F d) (New.LocField w) (quadExtSqrtMem F d)) = _
    rw [New.locMap_algebraMap]
    change algebraMap (quadExtField F d) (New.LocField w) (quadExtGalAut F d (quadExtSqrtMem F d)) = _
    rw [hσ, map_neg]
  have hrE0 : rE = 0 := by
    have hneg : rE = -rE := hfix.symm.trans hanti
    have h2r : (2 : New.LocField w) * rE = 0 := by
      calc (2 : New.LocField w) * rE = rE + rE := two_mul rE
        _ = rE + (-rE) := by nth_rw 2 [hneg]
        _ = 0 := add_neg_cancel _
    exact (mul_eq_zero.mp h2r).resolve_left two_ne_zero
  have hd0 : (d : quadExtField F d) = 0 := by
    have h0 : quadExtSqrtMem F d = 0 := (map_eq_zero (algebraMap (quadExtField F d) (New.LocField w))).mp hrE0
    rw [← QBCI.quadExtSqrtMem_sq_inert F d, h0, zero_pow two_ne_zero]
  exact hd.ne_zero (Nat.cast_injective (R := quadExtField F d) (by simpa using hd0))

def inertLocIntHom {d : ℕ} (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hinert : w.q = (w.below F).q ^ 2) :
    New.LocInt (w.below F) →+* New.LocInt w where
  toFun x := ⟨New.locMap (algebraMap F (quadExtField F d)) rfl x.1, by
    change Valued.v (New.locMap (algebraMap F (quadExtField F d)) rfl x.1) ≤ 1
    rw [QBCI.v_locIncl_inert F hd h2 hσ hwσ hinert]; exact x.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

def inertSigmaIntHom {d : ℕ} {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w) :
    New.LocInt w →+* New.LocInt w where
  toFun x := ⟨New.locMap (quadExtGalAut F d).toRingHom hwσ x.1, by
    change Valued.v (New.locMap (quadExtGalAut F d).toRingHom hwσ x.1) ≤ 1
    rw [QBCI.v_locSigma F hwσ]; exact x.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

lemma isLocalHom_inertLocIntHom {d : ℕ} (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hinert : w.q = (w.below F).q ^ 2) :
    IsLocalHom (inertLocIntHom hd h2 hσ hwσ hinert) :=
  ⟨fun {a} ha ↦ by_contra fun hna ↦ by
    have hv_lt : Valued.v (a.1 : New.LocField (w.below F)) < 1 :=
      (Valued.v (R := New.LocField (w.below F))).mem_maximalIdeal_iff.mp
        ((IsLocalRing.mem_maximalIdeal _).mpr hna)
    have hmem_w : inertLocIntHom hd h2 hσ hwσ hinert a ∈ IsLocalRing.maximalIdeal (New.LocInt w) :=
      (Valued.v (R := New.LocField w)).mem_maximalIdeal_iff.mpr (by
        change Valued.v (New.locMap (algebraMap F (quadExtField F d)) rfl a.1) < 1
        rwa [QBCI.v_locIncl_inert F hd h2 hσ hwσ hinert])
    exact ((IsLocalRing.mem_maximalIdeal _).mp hmem_w) ha⟩

lemma isLocalHom_inertSigmaIntHom {d : ℕ} {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w) :
    IsLocalHom (inertSigmaIntHom (F := F) hwσ) :=
  ⟨fun {a} ha ↦ by_contra fun hna ↦ by
    have hv_lt : Valued.v (a.1 : New.LocField w) < 1 :=
      (Valued.v (R := New.LocField w)).mem_maximalIdeal_iff.mp ((IsLocalRing.mem_maximalIdeal _).mpr hna)
    have hmem_w : inertSigmaIntHom (F := F) hwσ a ∈ IsLocalRing.maximalIdeal (New.LocInt w) :=
      (Valued.v (R := New.LocField w)).mem_maximalIdeal_iff.mpr (by
        change Valued.v (New.locMap (quadExtGalAut F d).toRingHom hwσ a.1) < 1
        rwa [QBCI.v_locSigma F hwσ])
    exact ((IsLocalRing.mem_maximalIdeal _).mp hmem_w) ha⟩

lemma inert_res_norm_surj {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hinert : w.q = (w.below F).q ^ 2) :
    let _ := isLocalHom_inertLocIntHom hd h2 hσ hwσ hinert
    let _ := isLocalHom_inertSigmaIntHom (F := F) hwσ
    let ι_res := IsLocalRing.ResidueField.map (inertLocIntHom hd h2 hσ hwσ hinert)
    let σ_res := IsLocalRing.ResidueField.map (inertSigmaIntHom (F := F) hwσ)
    (∀ z : New.ResField w, σ_res z = z ^ (w.below F).q) ∧
    ∀ u_res : (New.ResField (w.below F))ˣ,
      ∃ y_res : (New.ResField w)ˣ, y_res ^ ((w.below F).q + 1) = Units.map ι_res.toMonoidHom u_res := by
  let _ := isLocalHom_inertLocIntHom hd h2 hσ hwσ hinert
  let _ := isLocalHom_inertSigmaIntHom (F := F) hwσ
  let v := w.below F
  let ι : New.LocField v →+* New.LocField w :=
    New.locMap (algebraMap F (quadExtField F d)) rfl
  let σ : New.LocField w →+* New.LocField w := New.locMap (quadExtGalAut F d).toRingHom hwσ
  have h2v : Valued.v (2 : New.LocField v) = 1 := v_two_eq_one_of_inert hd hd8 h2 hσ hwσ
  have hv_incl : ∀ x : New.LocField v, Valued.v (ι x) = Valued.v x :=
    QBCI.v_locIncl_inert F hd h2 hσ hwσ hinert
  let ι_res := IsLocalRing.ResidueField.map (inertLocIntHom hd h2 hσ hwσ hinert)
  let σ_res := IsLocalRing.ResidueField.map (inertSigmaIntHom (F := F) hwσ)
  have hσ_comp_ι : ∀ z : New.ResField v, σ_res (ι_res z) = ι_res z := fun z ↦ by
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z
    change IsLocalRing.residue _ (inertSigmaIntHom hwσ (inertLocIntHom hd h2 hσ hwσ hinert x)) =
      IsLocalRing.residue _ (inertLocIntHom hd h2 hσ hwσ hinert x)
    congr 1; exact Subtype.ext (QBCI.locSigma_comp_locIncl F hwσ x.1)
  let rE : New.LocField w := algebraMap (quadExtField F d) (New.LocField w) (quadExtSqrtMem F d)
  have hrE_ne : rE ≠ 0 := fun h0 ↦ hd.ne_zero <| Nat.cast_injective (R := quadExtField F d) <| by
    have hq : quadExtSqrtMem F d = 0 := (map_eq_zero _).mp h0
    simpa [hq] using (QBCI.quadExtSqrtMem_sq_inert F d).symm
  obtain ⟨er, her⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr hrE_ne)
  let m : ℤ := Multiplicative.toAdd er
  let α : New.LocField w := rE * (ι (New.uniformizer v : New.LocField v)) ^ m
  have hα_v : Valued.v α = 1 := by
    dsimp only [α]
    have hexp_inv : (WithZero.exp (-1 : ℤ)) ^ m = WithZero.exp (-m) := by
      rw [← WithZero.exp_zsmul]; simp
    rw [map_mul, ← her, map_zpow₀, hv_incl, New.v_uniformizer, hexp_inv,
      show (er : WithZero (Multiplicative ℤ)) = WithZero.exp m from rfl,
      ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
  have hσα : σ α = -α := by
    dsimp only [α]
    rw [map_mul, map_zpow₀, QBCI.locSigma_comp_locIncl]
    have hσr : σ rE = -rE := by
      change σ (algebraMap (quadExtField F d) (New.LocField w) (quadExtSqrtMem F d)) = _
      rw [New.locMap_algebraMap]
      change algebraMap (quadExtField F d) (New.LocField w) (quadExtGalAut F d (quadExtSqrtMem F d)) = _
      rw [hσ, map_neg]
    rw [hσr, neg_mul]
  let β : New.ResField w := IsLocalRing.residue (New.LocInt w) ⟨α, hα_v.le⟩
  have hσβ : σ_res β = -β := by
    change IsLocalRing.residue (New.LocInt w) (inertSigmaIntHom hwσ ⟨α, hα_v.le⟩) =
      -IsLocalRing.residue (New.LocInt w) ⟨α, hα_v.le⟩
    rw [← map_neg]; congr 1; exact Subtype.ext hσα
  have hβ_ne : β ≠ 0 := fun h0 ↦ by
    rw [IsLocalRing.residue_eq_zero_iff] at h0
    exact ((Valued.v (R := New.LocField w)).mem_maximalIdeal_iff.mp h0).ne hα_v
  have h2w_res : (2 : New.ResField w) ≠ 0 := fun h0 ↦ by
    have h2w_v : Valued.v (2 : New.LocField w) = 1 := by
      rw [show (2 : New.LocField w) = ι 2 from (map_ofNat ι 2).symm, hv_incl, h2v]
    rw [show (2 : New.ResField w) = IsLocalRing.residue (New.LocInt w) 2 from (map_ofNat _ 2).symm,
      IsLocalRing.residue_eq_zero_iff] at h0
    exact ((Valued.v (R := New.LocField w)).mem_maximalIdeal_iff.mp h0).ne h2w_v
  have hβ_nfix : σ_res β ≠ β := fun h ↦ by
    rw [hσβ] at h
    have h2β : (2 : New.ResField w) * β = 0 := by linear_combination -h
    exact hβ_ne ((mul_eq_zero.mp h2β).resolve_left h2w_res)
  let _ : Algebra (New.ResField v) (New.ResField w) := ι_res.toAlgebra
  let _ : Fintype (New.ResField v) := Fintype.ofFinite _
  let _ : Fintype (New.ResField w) := Fintype.ofFinite _
  have hcard_v : Fintype.card (New.ResField v) = v.q := by
    rw [← Nat.card_eq_fintype_card, New.card_ResField]
  have hcard_w : Fintype.card (New.ResField w) = v.q ^ 2 := by
    rw [← Nat.card_eq_fintype_card, New.card_ResField, hinert]
  have hq_gt : 1 < v.q := hcard_v ▸ Fintype.one_lt_card
  have hfin2 : Module.finrank (New.ResField v) (New.ResField w) = 2 := by
    have hp := Module.card_eq_pow_finrank (K := New.ResField v) (V := New.ResField w)
    rw [hcard_w, hcard_v] at hp
    exact (Nat.pow_right_injective hq_gt hp.symm)
  have hspan_top : Submodule.span (New.ResField v) ({1, β} : Set (New.ResField w)) = ⊤ := by
    let S₁ : Submodule (New.ResField v) (New.ResField w) := Submodule.span (New.ResField v) {1}
    let S₂ : Submodule (New.ResField v) (New.ResField w) := Submodule.span (New.ResField v) {1, β}
    have hS1_lt : S₁ < S₂ := lt_of_le_of_ne
      (Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))) fun heq ↦ by
      have hβ1 : β ∈ S₁ := heq ▸ Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hβ1
      have hβ_eq : ι_res c = β := by simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using hc
      exact hβ_nfix (hβ_eq ▸ hσ_comp_ι c)
    have hfin_lt : 1 < Module.finrank (New.ResField v) S₂ := by
      rw [← finrank_span_singleton (K := New.ResField v) (one_ne_zero (α := New.ResField w))]
      exact Submodule.finrank_lt_finrank_of_lt hS1_lt
    have hfin_le : Module.finrank (New.ResField v) S₂ ≤ 2 := (Submodule.finrank_le _).trans hfin2.le
    have hfin_S2 : Module.finrank (New.ResField v) S₂ = 2 := by omega
    exact Submodule.eq_top_of_finrank_eq (hfin_S2.trans hfin2.symm)
  have hβ2_range : β ^ 2 ∈ Set.range ι_res := by
    have hβ2_mem : β ^ 2 ∈ Submodule.span (New.ResField v) ({1} : Set (New.ResField w)) := by
      have hS2 : β ^ 2 ∈ (⊤ : Submodule (New.ResField v) (New.ResField w)) := Submodule.mem_top
      rw [← hspan_top, Submodule.mem_span_pair] at hS2
      obtain ⟨a, b, hab⟩ := hS2
      have hfix2 : σ_res (β ^ 2) = β ^ 2 := by rw [map_pow, hσβ, neg_sq]
      have hσ_rhs : σ_res (a • (1 : New.ResField w) + b • β) = a • (1 : New.ResField w) - b • β := by
        simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_one, map_add,
          map_mul, hσ_comp_ι, hσβ, mul_neg, sub_eq_add_neg]
      rw [← hab, hσ_rhs] at hfix2
      have h2bβ : (2 : New.ResField w) * (ι_res b * β) = 0 := by
        have h' : (ι_res a + ι_res b * β) - (ι_res a - ι_res b * β) = 0 := by
          simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using sub_eq_zero.mpr hfix2.symm
        linear_combination h'
      have hb0 : b = 0 := ι_res.injective (by
        simpa using (mul_eq_zero.mp ((mul_eq_zero.mp h2bβ).resolve_left h2w_res)).resolve_right hβ_ne)
      rw [hb0, zero_smul, add_zero] at hab
      exact hab ▸ Submodule.smul_mem _ a (Submodule.subset_span rfl)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hβ2_mem
    exact ⟨c, by simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using hc⟩
  let p := ringChar (New.ResField v)
  have _ : Fact p.Prime := ⟨CharP.char_is_prime (New.ResField v) p⟩
  obtain ⟨e, -, he_card⟩ := FiniteField.card (New.ResField v) p
  have _ : CharP (New.ResField w) p := (RingHom.charP_iff_charP ι_res p).mp inferInstance
  let frob : New.ResField w →+* New.ResField w :=
    { toFun := fun z ↦ z ^ v.q
      map_one' := one_pow _
      map_mul' := fun x y ↦ mul_pow x y _
      map_zero' := zero_pow (by rw [← hcard_v]; exact Fintype.card_ne_zero)
      map_add' := fun x y ↦ by rw [← hcard_v, he_card]; exact add_pow_char_pow x y p (e : ℕ) }
  have hfrob_ι : ∀ c : New.ResField v, frob (ι_res c) = ι_res c := fun c ↦ by
    change (ι_res c) ^ v.q = ι_res c
    rw [← map_pow, ← hcard_v]
    congr 1; exact FiniteField.pow_card c
  have hfrob_β_ne : frob β ≠ β := fun hfβ ↦ by
    have hfix_all : ∀ z : New.ResField w, frob z = z := fun z ↦ by
      have hz : z ∈ Submodule.span (New.ResField v) ({1, β} : Set (New.ResField w)) :=
        hspan_top ▸ Submodule.mem_top
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hz
      simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_one, map_add, map_mul,
        hfrob_ι, hfβ]
    let P : Polynomial (New.ResField w) := Polynomial.X ^ v.q - Polynomial.X
    have hP_ne : P ≠ 0 := fun h0 ↦ by
      have hc := congrArg (fun Q : Polynomial (New.ResField w) ↦ Q.coeff v.q) h0
      simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
        ↓reduceIte, Polynomial.coeff_zero] at hc
      have hne1 : (1 : ℕ) ≠ v.q := hq_gt.ne
      simp [hne1] at hc
    have hle : (Finset.univ : Finset (New.ResField w)).card ≤ P.natDegree := by
      calc (Finset.univ : Finset (New.ResField w)).card
          ≤ P.roots.toFinset.card := Finset.card_le_card fun z _ ↦ Multiset.mem_toFinset.mpr
            ((Polynomial.mem_roots hP_ne).mpr (by
              simp only [P, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
                Polynomial.eval_X, sub_eq_zero]
              exact hfix_all z))
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' _
    have hP_deg : P.natDegree ≤ v.q :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    rw [Finset.card_univ, hcard_w] at hle
    nlinarith [hle.trans hP_deg]
  have hfrob_eq_σ : ∀ z : New.ResField w, σ_res z = z ^ v.q := fun z ↦ by
    obtain ⟨c, hc⟩ := hβ2_range
    have hfrob_sq : (frob β) ^ 2 = β ^ 2 := by rw [← map_pow, ← hc, hfrob_ι]
    have hfrob_neg : frob β = -β := (sq_eq_sq_iff_eq_or_eq_neg.mp hfrob_sq).resolve_left hfrob_β_ne
    have hz : z ∈ Submodule.span (New.ResField v) ({1, β} : Set (New.ResField w)) :=
      hspan_top ▸ Submodule.mem_top
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hz
    change σ_res (ι_res a * 1 + ι_res b * β) = frob (ι_res a * 1 + ι_res b * β)
    simp only [mul_one, map_add, map_mul, hσ_comp_ι, hfrob_ι, hσβ, hfrob_neg]
  refine ⟨hfrob_eq_σ, fun u_res ↦ ?_⟩
  let N_res : (New.ResField w)ˣ →* (New.ResField w)ˣ := powMonoidHom (v.q + 1)
  have hker_le : Fintype.card N_res.ker ≤ v.q + 1 := by
    let P : Polynomial (New.ResField w) := Polynomial.X ^ (v.q + 1) - 1
    have hP_ne : P ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (by omega) 1
    let f_ker : N_res.ker → P.roots.toFinset := fun y ↦
      ⟨(y.1 : New.ResField w), Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr (by
        have hy : (y.1 : (New.ResField w)ˣ) ^ (v.q + 1) = 1 := y.2
        simp only [P, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_one, sub_eq_zero]
        exact congrArg Units.val hy))⟩
    calc Fintype.card N_res.ker
        ≤ Fintype.card P.roots.toFinset :=
          Fintype.card_le_of_injective f_ker fun a b hab ↦
            Subtype.ext (Units.ext (congrArg Subtype.val hab))
      _ = P.roots.toFinset.card := Fintype.card_coe _
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' _
      _ ≤ v.q + 1 := (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  have hmul_card : Fintype.card N_res.ker * Fintype.card N_res.range = v.q ^ 2 - 1 := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      ← Nat.card_congr (QuotientGroup.quotientKerEquivRange N_res).toEquiv,
      ← Subgroup.index_eq_card, mul_comm, Subgroup.index_mul_card,
      Nat.card_eq_fintype_card, Fintype.card_units, hcard_w]
  have hrange_ge : v.q - 1 ≤ Fintype.card N_res.range := by
    have hq2 : v.q ^ 2 - 1 = (v.q + 1) * (v.q - 1) := by
      zify [show 1 ≤ v.q from hq_gt.le, show 1 ≤ v.q ^ 2 from Nat.one_le_pow 2 _ (by omega)]; ring
    nlinarith [hmul_card, hker_le, hq2]
  let ι_u := Units.map ι_res.toMonoidHom
  have hrange_le : N_res.range ≤ ι_u.range := by
    rintro _ ⟨y, rfl⟩
    have hfix : σ_res (N_res y : New.ResField w) = (N_res y : New.ResField w) := by
      change σ_res ((y : New.ResField w) ^ (v.q + 1)) = (y : New.ResField w) ^ (v.q + 1)
      rw [hfrob_eq_σ]
      conv_lhs => rw [pow_succ, mul_pow, ← pow_mul, ← sq, ← hcard_w, FiniteField.pow_card]
      exact (pow_succ' _ _).symm
    have hz : (N_res y : New.ResField w) ∈ Submodule.span (New.ResField v) ({1, β} : Set (New.ResField w)) :=
      hspan_top ▸ Submodule.mem_top
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hz
    have hσ_rhs : σ_res (a • (1 : New.ResField w) + b • β) = a • (1 : New.ResField w) - b • β := by
      simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_one, map_add,
        map_mul, hσ_comp_ι, hσβ, mul_neg, sub_eq_add_neg]
    rw [← hab, hσ_rhs] at hfix
    have h2bβ : (2 : New.ResField w) * (ι_res b * β) = 0 := by
      have h' : (ι_res a + ι_res b * β) - (ι_res a - ι_res b * β) = 0 := by
        simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using sub_eq_zero.mpr hfix.symm
      linear_combination h'
    have hb0 : b = 0 := ι_res.injective (by
      simpa using (mul_eq_zero.mp ((mul_eq_zero.mp h2bβ).resolve_left h2w_res)).resolve_right hβ_ne)
    rw [hb0, zero_smul, add_zero, Algebra.smul_def, mul_one, RingHom.algebraMap_toAlgebra] at hab
    have ha_ne : a ≠ 0 := fun h0 ↦ (N_res y).ne_zero (by rw [← hab, h0, map_zero])
    exact ⟨Units.mk0 a ha_ne, Units.ext hab⟩
  have hcard_iu : Nat.card ι_u.range = v.q - 1 := by
    have hinj : Function.Injective ι_u := fun a b h ↦ Units.ext (ι_res.injective (congrArg Units.val h))
    let e_iu : (New.ResField v)ˣ ≃ ι_u.range :=
      Equiv.ofBijective ι_u.rangeRestrict ⟨fun a b hab ↦ hinj (congrArg Subtype.val hab),
        fun ⟨_, a, rfl⟩ ↦ ⟨a, rfl⟩⟩
    rw [← Nat.card_congr e_iu, Nat.card_eq_fintype_card, Fintype.card_units, hcard_v]
  have hrange_ge_nat : v.q - 1 ≤ Nat.card N_res.range := by
    rw [Nat.card_eq_fintype_card]; exact hrange_ge
  have hrange_eq : N_res.range = ι_u.range :=
    Subgroup.eq_of_le_of_card_ge hrange_le (hcard_iu ▸ hrange_ge_nat)
  have hmem : ι_u u_res ∈ N_res.range := hrange_eq ▸ (⟨u_res, rfl⟩ : ι_u u_res ∈ ι_u.range)
  exact hmem

end Lib.HilbertGalois.QBCNN
