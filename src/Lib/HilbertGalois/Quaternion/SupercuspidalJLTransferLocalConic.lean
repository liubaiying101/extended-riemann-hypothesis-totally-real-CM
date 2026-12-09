module

public import Lib.HilbertGalois.Interface.QuaternionDefs
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Analysis.Normed.Ring.Ultra

/-!
# Local integral conic solver for unramified residue characteristic `≠ 2`

Extracted from `SupercuspidalJLTransferConic` to respect the 400-LOC limit:
`exists_local_conic_int`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.SJL

variable {F : Type} [Field F] [NumberField F]

private lemma exists_residue_conic {κ : Type*} [Field κ] [Finite κ]
    {α β : κ} (hα : α ≠ 0) (hβ : β ≠ 0) : ∃ s t : κ, α * s ^ 2 + β * t ^ 2 = 1 := by
  classical
  let _ := Fintype.ofFinite κ
  have hcard (g : κ → κ) (hg_inj : ∀ x y, g x = g y → x = y ∨ x = -y)
      (hg0 : ∀ x, g x = g 0 → x = 0) : Fintype.card κ + 1 ≤ 2 * (Finset.univ.image g).card := by
    have hsum := Finset.card_eq_sum_card_fiberwise (f := g) (s := Finset.univ)
      (t := Finset.univ.image g) fun x _ ↦ Finset.mem_image_of_mem g (Finset.mem_univ x)
    have h0 : g 0 ∈ Finset.univ.image g := Finset.mem_image_of_mem g (Finset.mem_univ 0)
    rw [Finset.card_univ, ← Finset.add_sum_erase _ _ h0] at hsum
    have h1 : (Finset.univ.filter (fun x : κ ↦ g x = g 0)).card ≤ 1 := Finset.card_le_one.mpr
      fun x hx y hy ↦ by rw [hg0 x (Finset.mem_filter.mp hx).2, hg0 y (Finset.mem_filter.mp hy).2]
    have h2 : ∑ y ∈ (Finset.univ.image g).erase (g 0),
          (Finset.univ.filter (fun x : κ ↦ g x = y)).card ≤ ((Finset.univ.image g).card - 1) * 2 := by
      rw [← Finset.card_erase_of_mem h0, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun y hy ↦ ?_
      obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hy)
      exact (Finset.card_le_card (t := {x₀, -x₀}) fun x hx ↦ by
        simpa using hg_inj x x₀ (Finset.mem_filter.mp hx).2).trans Finset.card_le_two
    have hp : 1 ≤ (Finset.univ.image g).card := Finset.card_pos.mpr ⟨g 0, h0⟩
    omega
  have sqd {x y : κ} (h : x ^ 2 = y ^ 2) : x = y ∨ x = -y := by
    simpa [sub_eq_zero, add_eq_zero_iff_eq_neg] using
      mul_eq_zero.mp (show (x - y) * (x + y) = 0 by linear_combination h)
  let S₁ := Finset.univ.image (fun s : κ ↦ α * s ^ 2)
  let S₂ := Finset.univ.image (fun t : κ ↦ 1 - β * t ^ 2)
  have h1 : Fintype.card κ + 1 ≤ 2 * S₁.card := hcard _ (fun _ _ h ↦ sqd (mul_left_cancel₀ hα h))
    (fun _ h ↦ sq_eq_zero_iff.mp (mul_left_cancel₀ hα (by simpa using h)))
  have h2 : Fintype.card κ + 1 ≤ 2 * S₂.card :=
    hcard _ (fun _ _ h ↦ sqd (mul_left_cancel₀ hβ (by linear_combination -h)))
      (fun _ h ↦ sq_eq_zero_iff.mp (mul_left_cancel₀ hβ (by linear_combination -h)))
  have hnd : ¬ Disjoint S₁ S₂ := fun hd ↦ by
    have hu := Finset.card_le_univ (S₁ ∪ S₂); rw [Finset.card_union_of_disjoint hd] at hu; omega
  obtain ⟨z, hz1, hz2⟩ := Finset.not_disjoint_iff.mp hnd
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hz1
  obtain ⟨t, _, hst⟩ := Finset.mem_image.mp hz2
  exact ⟨s, t, by linear_combination -hst⟩

lemma exists_local_conic_int (D : QuatAlg F) (v : New.FinPlace F)
    (h2 : Valued.v (algebraMap F (New.LocField v) 2) = 1)
    (ha : Valued.v (algebraMap F (New.LocField v) D.a) = 1)
    (hb : Valued.v (algebraMap F (New.LocField v) D.b) = 1) :
    ∃ x y : New.LocInt v, algebraMap F (New.LocField v) D.a * (x : New.LocField v) ^ 2 +
      algebraMap F (New.LocField v) D.b * (y : New.LocField v) ^ 2 = 1 := by
  let R := New.LocInt v
  have : Finite (IsLocalRing.ResidueField R) := New.instFiniteResField v
  have mk_unit {z : New.LocField v} (hz : Valued.v z = 1) : ∃ u : Rˣ, (u : New.LocField v) = z :=
    ⟨⟨⟨z, (New.mem_LocInt).mpr hz.le⟩, ⟨z⁻¹, (New.mem_LocInt).mpr (by simp [hz])⟩,
      Subtype.ext (mul_inv_cancel₀ (Valued.v.ne_zero_iff.mp (by simp [hz]))),
      Subtype.ext (inv_mul_cancel₀ (Valued.v.ne_zero_iff.mp (by simp [hz])))⟩, rfl⟩
  obtain ⟨ua, hua⟩ := mk_unit ha; obtain ⟨ub, hub⟩ := mk_unit hb
  have h2v : Valued.v (2 : New.LocField v) = 1 := by simpa [map_ofNat] using h2
  obtain ⟨s, t, hst⟩ := exists_residue_conic
    (ua.isUnit.map (IsLocalRing.residue R)).ne_zero (ub.isUnit.map (IsLocalRing.residue R)).ne_zero
  have lift_first {A B : R} (uA : Rˣ) (hAu : (uA : R) = A) {s₀ t₀ : IsLocalRing.ResidueField R}
      (hs₀ : s₀ ≠ 0) (hst₀ : IsLocalRing.residue R A * s₀ ^ 2 + IsLocalRing.residue R B * t₀ ^ 2 = 1) :
      ∃ x y : R, A * x ^ 2 + B * y ^ 2 = 1 := by
    obtain ⟨x₀, rfl⟩ := IsLocalRing.residue_surjective s₀
    obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective t₀
    let c : R := (uA⁻¹ : Rˣ) * (1 - B * y ^ 2)
    have hlt0 : Valued.v ((x₀ : New.LocField v) ^ 2 - c) < 1 := by
      have hnotu : ¬ IsUnit (x₀ ^ 2 - c) := by
        refine (IsLocalRing.residue_ne_zero_iff_isUnit (x₀ ^ 2 - c)).not.mp (not_not.mpr ?_)
        have hAu_res : IsLocalRing.residue R ((uA⁻¹ : Rˣ) : R) * IsLocalRing.residue R A = 1 := by
          rw [← map_mul, ← hAu, Units.inv_mul, map_one]
        simp only [c, map_sub, map_mul, map_pow, map_one]
        linear_combination IsLocalRing.residue R ((uA⁻¹ : Rˣ) : R) * hst₀ -
          IsLocalRing.residue R x₀ ^ 2 * hAu_res
      by_contra! hge
      have hcoe : ((x₀ ^ 2 - c : R) : New.LocField v) = (x₀ : New.LocField v) ^ 2 - c := by
        push_cast; rfl
      obtain ⟨u, hu⟩ := mk_unit (le_antisymm (x₀ ^ 2 - c).property (hcoe ▸ hge))
      exact hnotu (by convert u.isUnit using 1; exact Subtype.ext hu.symm)
    have hx0_v : Valued.v (x₀ : New.LocField v) = 1 := by
      have hx0u := (IsLocalRing.residue_ne_zero_iff_isUnit x₀).mp hs₀
      let hu := hx0u.unit
      have hmul : ((hu⁻¹ : Rˣ) : New.LocField v) * x₀ = 1 := by exact_mod_cast hx0u.val_inv_mul
      have hp : Valued.v ((hu⁻¹ : Rˣ) : New.LocField v) * Valued.v (x₀ : New.LocField v) = 1 := by
        rw [← map_mul, hmul, map_one]
      exact le_antisymm x₀.property (not_lt.mp fun hlt ↦ lt_irrefl 1
        (hp ▸ (mul_le_mul_of_nonneg_right (hu⁻¹ : Rˣ).1.property zero_le).trans_lt (by simpa using hlt)))
    have hc_unit : Valued.v (c : New.LocField v) = 1 := by
      have hx02 : Valued.v ((x₀ : New.LocField v) ^ 2) = 1 := by simp [hx0_v]
      rw [show (c : New.LocField v) = (x₀ : New.LocField v) ^ 2 - ((x₀ : New.LocField v) ^ 2 - c) by ring]
      exact (Valuation.map_sub_eq_of_lt_left (Valued.v : Valuation (New.LocField v) _)
        (hlt0.trans_eq hx02.symm)).trans hx02
    open WithZeroTopology in
    have hcont : Continuous (fun z : R ↦ Valued.v ((z : New.LocField v) ^ 2 - c)) :=
      (Valued.continuous_valuation_of_surjective (v.valuedAdicCompletion_surjective F)).comp
        ((continuous_subtypeVal.pow 2).sub continuous_const)
    obtain ⟨z₀, -, hz₀_min⟩ :=
      (New.compactSpace_LocInt v).isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
    have hz₀_lt : Valued.v ((z₀ : New.LocField v) ^ 2 - c) < 1 :=
      (hz₀_min (Set.mem_univ x₀)).trans_lt hlt0
    have hz₀_eq : (z₀ : New.LocField v) ^ 2 = c := by
      by_contra hne
      have hpos : 0 < Valued.v ((z₀ : New.LocField v) ^ 2 - c) :=
        pos_iff_ne_zero.mpr (Valued.v.ne_zero_iff.mpr (sub_ne_zero.mpr hne))
      have hz₀_v : Valued.v (z₀ : New.LocField v) = 1 := by
        have hz2 : Valued.v ((z₀ : New.LocField v) ^ 2) = 1 := by
          rw [show (z₀ : New.LocField v) ^ 2 = c + ((z₀ : New.LocField v) ^ 2 - c) by ring]
          exact (Valuation.map_add_eq_of_lt_left (Valued.v : Valuation (New.LocField v) _)
            (hz₀_lt.trans_eq hc_unit.symm)).trans hc_unit
        exact (pow_eq_one_iff_of_nonneg zero_le two_ne_zero).mp
          (map_pow (Valued.v : Valuation (New.LocField v) _) (z₀ : New.LocField v) 2 ▸ hz2)
      have hz₀_ne : (z₀ : New.LocField v) ≠ 0 := Valued.v.ne_zero_iff.mp (by simp [hz₀_v])
      let z₁K : New.LocField v := ((z₀ : New.LocField v) + c / z₀) / 2
      have hdiff : z₁K - z₀ = (c - (z₀ : New.LocField v) ^ 2) / (2 * z₀) := by
        dsimp [z₁K]; field_simp [hz₀_ne, two_ne_zero]; ring
      have hv_diff : Valued.v (z₁K - z₀) < 1 := by
        rw [hdiff, map_div₀, map_mul, h2v, hz₀_v, mul_one, div_one, Valuation.map_sub_swap]; exact hz₀_lt
      let z₁ : R := ⟨z₁K, by
        rw [New.mem_LocInt, ← sub_add_cancel z₁K (z₀ : New.LocField v)]
        exact (Valuation.map_add_le_max' _ _ _).trans (max_le hv_diff.le z₀.property)⟩
      have hsq1 : (z₁ : New.LocField v) ^ 2 - c = (((z₀ : New.LocField v) ^ 2 - c) / (2 * z₀)) ^ 2 := by
        change z₁K ^ 2 - _ = _; dsimp [z₁K]; field_simp [hz₀_ne, two_ne_zero]; ring
      have hv1 : Valued.v ((z₁ : New.LocField v) ^ 2 - c) = Valued.v ((z₀ : New.LocField v) ^ 2 - c) ^ 2 := by
        rw [hsq1, map_pow, map_div₀, map_mul, h2v, hz₀_v, mul_one, div_one]
      have hlt1 : Valued.v ((z₁ : New.LocField v) ^ 2 - c) < Valued.v ((z₀ : New.LocField v) ^ 2 - c) := by
        rw [hv1, sq]; exact mul_lt_of_lt_one_right hpos hz₀_lt
      exact absurd (hz₀_min (Set.mem_univ z₁)) hlt1.not_ge
    have huA' : A * (uA⁻¹ : Rˣ) = 1 := by rw [← hAu, Units.mul_inv]
    have hz₀_R : z₀ ^ 2 = c := Subtype.ext hz₀_eq
    exact ⟨z₀, y, by linear_combination A * hz₀_R + (1 - B * y ^ 2) * huA'⟩
  obtain ⟨x, y, hxy⟩ : ∃ x y : R, (ua : R) * x ^ 2 + (ub : R) * y ^ 2 = 1 := by
    by_cases hs : s = 0
    · obtain ⟨y, x, h⟩ := lift_first (B := (ua : R)) ub rfl (s₀ := t) (t₀ := s)
        (fun ht0 ↦ by simp [hs, ht0] at hst) (by linear_combination hst)
      exact ⟨x, y, by linear_combination h⟩
    · exact lift_first (B := (ub : R)) ua rfl hs hst
  have hxy' := congrArg (fun z : R ↦ (z : New.LocField v)) hxy; push_cast at hxy'
  exact ⟨x, y, by simpa [hua, hub] using hxy'⟩

end Lib.HilbertGalois.SJL