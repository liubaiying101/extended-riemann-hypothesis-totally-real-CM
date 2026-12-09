module

public import Lib.HilbertGalois.BaseChange.QuatHaarScaling
import Lib.HilbertGalois.BaseChange.QuatAdelicTopology
import Lib.HilbertGalois.BaseChange.QuatMinkowskiBox
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Compact fundamental set for `Dˣ \ Dˣ(𝔸_F^f)`, `D` totally definite

Minkowski / Fujisaki-type compactness for a totally definite quaternion algebra `D` over a totally
real field `F`, by the Blichfeldt principle `quat_blichfeldt` on a compact open lattice `Λ`:
* `exists_quat_minkowski`: if `g Λ ⊆ Λ` there is `γ ∈ Dˣ` with `g⁻¹ γ ∈ Λ` and
  `|nrd (g⁻¹ γ)|_f ≥ c`, for a constant `c > 0` depending only on `Λ`;
* `exists_nsmul_inv_mul_mem`: elements `u ∈ Λ ∩ Dˣ(𝔸_F^f)` with `|nrd u|_f ≥ c` have inverses with
  bounded denominators, `M • (u⁻¹ Λ) ⊆ Λ`;
* `quat_exists_compact_cover`: `Dˣ(𝔸_F^f) = Dˣ · C` for a compact set `C`.
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section MinkowskiCover

variable {F : Type} [Field F] [NumberField F]

/-- **Bounded denominators of inverses**: let `Λ ⊆ D.AdelicRing` be a compact open additive
subgroup closed under multiplication and `c > 0`. There is `M ≠ 0` such that every
`u ∈ Dˣ(𝔸_F^f)` with `u ∈ Λ` and `|nrd u|_f ≥ c` satisfies `M • (u⁻¹ y) ∈ Λ` for all `y ∈ Λ`. -/
theorem exists_nsmul_inv_mul_mem (D : QuatAlg F) (Λ : AddSubgroup D.AdelicRing)
    (hΛc : IsCompact (Λ : Set D.AdelicRing)) (hΛo : IsOpen (Λ : Set D.AdelicRing))
    (hΛm : ∀ x ∈ Λ, ∀ y ∈ Λ, x * y ∈ Λ) {c : ℝ} (hc : 0 < c) :
    ∃ M : ℕ, M ≠ 0 ∧ ∀ u : D.QuatAdelic, (u : D.AdelicRing) ∈ Λ → c ≤ quatNrdAbs D u →
      ∀ y ∈ Λ, M • (((u⁻¹ : D.QuatAdelic) : D.AdelicRing) * y) ∈ Λ := by
  obtain ⟨N, hN_gt⟩ := exists_nat_gt ((c ^ 2)⁻¹)
  have hN_card : 1 < (N : ℝ) * c ^ 2 := by
    rwa [← div_lt_iff₀ (sq_pos_of_pos hc), one_div]
  refine ⟨Nat.factorial N, Nat.factorial_ne_zero N, fun u hu hcu y hy ↦ ?_⟩
  have hcard : 1 < (Fintype.card (Fin N) : ℝ) * quatNrdAbs D u ^ 2 := by
    rw [Fintype.card_fin]
    exact hN_card.trans_le (mul_le_mul_of_nonneg_left (by gcongr) (Nat.cast_nonneg N))
  obtain ⟨i, j, hij, z, hz_mem, hz_eq⟩ :=
    quat_blichfeldt D Λ hΛc hΛo u (fun w hw ↦ hΛm _ hu _ hw)
      (fun k : Fin N ↦ k.1 • y) (fun k ↦ Λ.nsmul_mem hy k.1) hcard
  have hij' : i.1 ≠ j.1 := Fin.val_injective.ne hij
  have hd_ex : ∃ d : ℕ, 0 < d ∧ d ≤ N ∧ ∃ w ∈ Λ, d • y = (u : D.AdelicRing) * w := by
    rcases lt_or_gt_of_ne hij' with hlt | hlt
    · refine ⟨j.1 - i.1, Nat.sub_pos_of_lt hlt, (Nat.sub_le _ _).trans j.isLt.le, -z,
        Λ.neg_mem hz_mem, ?_⟩
      have hsub : (j.1 - i.1) • y = j.1 • y - i.1 • y := by
        conv_rhs => rw [← Nat.sub_add_cancel hlt.le, add_nsmul]
        rw [add_sub_cancel_right]
      rw [hsub, ← neg_sub, hz_eq, mul_neg]
    · refine ⟨i.1 - j.1, Nat.sub_pos_of_lt hlt, (Nat.sub_le _ _).trans i.isLt.le, z,
        hz_mem, ?_⟩
      have hsub : (i.1 - j.1) • y = i.1 • y - j.1 • y := by
        conv_rhs => rw [← Nat.sub_add_cancel hlt.le, add_nsmul]
        rw [add_sub_cancel_right]
      rw [hsub, hz_eq]
  obtain ⟨d, hd_pos, hd_le, w, hw_mem, hw_eq⟩ := hd_ex
  obtain ⟨q, hq⟩ := Nat.dvd_factorial hd_pos hd_le
  have hmul : Nat.factorial N • (((u⁻¹ : D.QuatAdelic) : D.AdelicRing) * y) = q • w := by
    have hq_mul : Nat.factorial N • y = q • ((u : D.AdelicRing) * w) := by
      rw [hq, mul_nsmul, hw_eq]
    calc Nat.factorial N • (((u⁻¹ : D.QuatAdelic) : D.AdelicRing) * y)
        = ((u⁻¹ : D.QuatAdelic) : D.AdelicRing) * (Nat.factorial N • y) :=
          (mul_smul_comm _ _ _).symm
      _ = ((u⁻¹ : D.QuatAdelic) : D.AdelicRing) * (q • ((u : D.AdelicRing) * w)) := by
          rw [hq_mul]
      _ = q • ((((u⁻¹ : D.QuatAdelic) : D.AdelicRing) * (u : D.AdelicRing)) * w) := by
          rw [mul_smul_comm, mul_assoc]
      _ = q • w := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  rw [hmul]
  exact Λ.nsmul_mem hw_mem q

variable [NumberField.IsTotallyReal F]

/-- **Minkowski step**: for totally definite `D` and a compact open additive subgroup
`Λ ⊆ D.AdelicRing` there is `c > 0` such that every `g ∈ Dˣ(𝔸_F^f)` with `g Λ ⊆ Λ` admits a global
unit `γ ∈ Dˣ` with `g⁻¹ γ ∈ Λ` and `|nrd (g⁻¹ γ)|_f ≥ c`. -/
theorem exists_quat_minkowski (D : QuatAlg F) (hD : D.IsDefiniteQuat)
    (Λ : AddSubgroup D.AdelicRing) (hΛc : IsCompact (Λ : Set D.AdelicRing))
    (hΛo : IsOpen (Λ : Set D.AdelicRing)) :
    ∃ c : ℝ, 0 < c ∧ ∀ g : D.QuatAdelic, (∀ y ∈ Λ, (g : D.AdelicRing) * y ∈ Λ) →
      ∃ γ : D.Carrierˣ, ((g⁻¹ * D.diagEmb γ : D.QuatAdelic) : D.AdelicRing) ∈ Λ ∧
        c ≤ quatNrdAbs D (g⁻¹ * D.diagEmb γ) := by
  obtain ⟨C, hC_pos, hbox⟩ := exists_quat_box D Λ hΛo
  refine ⟨C⁻¹, inv_pos.mpr hC_pos, fun g hg ↦ ?_⟩
  set d := Module.finrank ℚ F
  have hd_pos : 0 < d := Module.finrank_pos
  have hg_pos : 0 < quatNrdAbs D g := quatNrdAbs_pos D g
  obtain ⟨T, hT_gt, hT_le⟩ :=
    exists_nat_pow_mul_bounds (sq_pos_of_pos hg_pos) (by positivity : 0 < 4 * d)
  obtain ⟨f, hf_inj, hf_mem, hf_norm⟩ := hbox T
  have hcard : 1 < (Fintype.card (Fin 4 → Fin d → Fin (T + 1)) : ℝ) * quatNrdAbs D g ^ 2 := by
    have hcard_eq : (Fintype.card (Fin 4 → Fin d → Fin (T + 1)) : ℝ) = ((T : ℝ) + 1) ^ (4 * d) := by
      simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      rw [← pow_mul, mul_comm d 4]
    rw [hcard_eq]
    exact hT_gt
  obtain ⟨c₁, c₂, hne, y, hy_mem, hy_eq⟩ :=
    quat_blichfeldt D Λ hΛc hΛo g hg (fun c ↦ quatMap (algebraMap F (New.𝔸f F)) (f c)) hf_mem hcard
  have hx_ne : f c₁ - f c₂ ≠ 0 := sub_ne_zero.mpr (hf_inj.ne hne)
  have hx_unit : IsUnit (f c₁ - f c₂) := isUnit_of_ne_zero_of_isDefiniteQuat D hD hx_ne
  let γ : D.Carrierˣ := hx_unit.unit
  refine ⟨γ, ?_, ?_⟩
  · have hγ_eq : ((D.diagEmb γ : D.QuatAdelic) : D.AdelicRing) = (g : D.AdelicRing) * y := by
      change quatMap (algebraMap F (New.𝔸f F)) (f c₁ - f c₂) = (g : D.AdelicRing) * y
      rw [map_sub, hy_eq]
    rw [Units.val_mul, hγ_eq, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    exact hy_mem
  · have h_prod_le : (T : ℝ) ^ (2 * d) * quatNrdAbs D g ≤ 1 := by
      have hsq : ((T : ℝ) ^ (2 * d) * quatNrdAbs D g) ^ 2 ≤ 1 := by
        calc ((T : ℝ) ^ (2 * d) * quatNrdAbs D g) ^ 2
            = (T : ℝ) ^ (2 * d * 2) * quatNrdAbs D g ^ 2 := by rw [mul_pow, ← pow_mul]
          _ = (T : ℝ) ^ (4 * d) * quatNrdAbs D g ^ 2 := by ring_nf
          _ ≤ 1 := hT_le
      nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) T) (2 * d), hg_pos]
    have hnrd_ne : D.nrd (γ : D.Carrier) ≠ 0 := (γ.isUnit.map D.nrd.toMonoidHom).ne_zero
    have hnorm_ne : Algebra.norm ℚ (D.nrd (γ : D.Carrier)) ≠ 0 :=
      Algebra.norm_ne_zero_iff.mpr hnrd_ne
    have hnorm_pos : 0 < |((Algebra.norm ℚ (D.nrd (γ : D.Carrier)) : ℚ) : ℝ)| :=
      abs_pos.mpr (Rat.cast_ne_zero.mpr hnorm_ne)
    have hnorm_le : |((Algebra.norm ℚ (D.nrd (γ : D.Carrier)) : ℚ) : ℝ)| ≤ C * (T : ℝ) ^ (2 * d) :=
      hf_norm c₁ c₂
    have hmul_le : quatNrdAbs D g * |((Algebra.norm ℚ (D.nrd (γ : D.Carrier)) : ℚ) : ℝ)| ≤ C := by
      calc quatNrdAbs D g * |((Algebra.norm ℚ (D.nrd (γ : D.Carrier)) : ℚ) : ℝ)|
          ≤ quatNrdAbs D g * (C * (T : ℝ) ^ (2 * d)) :=
            mul_le_mul_of_nonneg_left hnorm_le hg_pos.le
        _ = C * ((T : ℝ) ^ (2 * d) * quatNrdAbs D g) := by ring
        _ ≤ C * 1 := mul_le_mul_of_nonneg_left h_prod_le hC_pos.le
        _ = C := mul_one C
    rw [map_mul, map_inv, quatNrdAbs_diagEmb, ← mul_inv]
    exact (inv_le_inv₀ hC_pos (mul_pos hg_pos hnorm_pos)).mpr hmul_le

/-- **Compact fundamental set**: for a totally definite quaternion algebra `D` over a totally real
field there is a compact `C ⊆ Dˣ(𝔸_F^f)` with `Dˣ(𝔸_F^f) = Dˣ · C`. -/
theorem quat_exists_compact_cover (D : QuatAlg F) (hD : D.IsDefiniteQuat) :
    ∃ C : Set D.QuatAdelic, IsCompact C ∧
      ∀ g : D.QuatAdelic, ∃ γ : D.Carrierˣ, ∃ c ∈ C, g = D.diagEmb γ * c := by
  obtain ⟨Λ, hΛc, hΛo, hΛm, m, hm0, hm1⟩ := exists_quat_compact_open_lattice D
  obtain ⟨c, hc, hmink⟩ := exists_quat_minkowski D hD Λ hΛc hΛo
  obtain ⟨M, hM, hinv⟩ := exists_nsmul_inv_mul_mem D Λ hΛc hΛo hΛm hc
  refine ⟨{u : D.QuatAdelic | (M * m) • (u : D.AdelicRing) ∈ Λ ∧
    ((u⁻¹ : D.QuatAdelic) : D.AdelicRing) ∈ Λ}, ?_, ?_⟩
  · exact isCompact_quatAdelic_setOf D hΛc hΛc (mul_ne_zero hM hm0)
  · intro g
    obtain ⟨γ₁, hg₁⟩ := exists_diagEmb_mul_lattice_subset D Λ hΛc hΛo g
    obtain ⟨γ₂, hv_mem, hv_nrd⟩ := hmink (D.diagEmb γ₁ * g) hg₁
    set v : D.QuatAdelic := (D.diagEmb γ₁ * g)⁻¹ * D.diagEmb γ₂
    refine ⟨γ₁⁻¹ * γ₂, v⁻¹, ⟨?_, ?_⟩, ?_⟩
    · have h1 := hinv v hv_mem hv_nrd (m • (1 : D.AdelicRing)) hm1
      have heq : M • (((v⁻¹ : D.QuatAdelic) : D.AdelicRing) * (m • (1 : D.AdelicRing))) =
          (M * m) • ((v⁻¹ : D.QuatAdelic) : D.AdelicRing) := by
        rw [mul_smul_comm, mul_one, ← mul_nsmul, mul_comm]
      rwa [← heq]
    · simpa only [inv_inv] using hv_mem
    · simp only [v, mul_inv_rev, inv_inv, map_mul, map_inv, mul_assoc]
      group

end MinkowskiCover

end Lib.HilbertGalois.BaseChange
