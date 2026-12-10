module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeLocalDefs
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP02
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCR

section LocalRamHelpers
variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

lemma mem_index_two_mul_iff {G : Type*} [Group G] {H : Subgroup G}
    (h2 : H.index = 2) (a b : G) : a * b ∈ H ↔ (a ∈ H ↔ b ∈ H) := by
  by_cases ha : a ∈ H
  · simp [ha, H.mul_mem_cancel_left ha]
  · by_cases hb : b ∈ H
    · simp [hb, ha, H.mul_mem_cancel_right hb]
    · simp only [ha, hb, iff_self, iff_true]
      have hcard : Nat.card (G ⧸ H) = 2 := h2
      have hfin : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero (by omega)
      let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
      have ha_ne : ((a⁻¹ : G) : G ⧸ H) ≠ ((1 : G) : G ⧸ H) := by
        intro h1
        rw [QuotientGroup.eq, inv_inv, mul_one] at h1
        exact ha h1
      have hb_ne : ((b : G) : G ⧸ H) ≠ ((1 : G) : G ⧸ H) := by
        intro h1
        rw [QuotientGroup.eq, mul_one, inv_mem_iff] at h1
        exact hb h1
      have hfin2 : (Finset.univ : Finset (G ⧸ H)) =
          {((1 : G) : G ⧸ H), ((a⁻¹ : G) : G ⧸ H)} := by
        refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
        rw [Finset.card_pair ha_ne.symm, Finset.card_univ, Fintype.card_eq_nat_card, hcard]
      have hmem : ((b : G) : G ⧸ H) ∈
          ({((1 : G) : G ⧸ H), ((a⁻¹ : G) : G ⧸ H)} : Finset (G ⧸ H)) := by
        rw [← hfin2]; exact Finset.mem_univ _
      have hab : ((a⁻¹ : G) : G ⧸ H) = ((b : G) : G ⧸ H) := by
        simpa [hb_ne, eq_comm] using hmem
      have hq := QuotientGroup.eq.mp hab
      simpa using hq

lemma resField_sq_index_two {d : ℕ} (hd8 : d % 8 = 1)
    (w : New.FinPlace (quadExtField F d)) (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2) :
    (powMonoidHom 2 : (New.ResField (w.below F))ˣ →* (New.ResField (w.below F))ˣ).range.index = 2 := by
  let v := w.below F
  let k := New.ResField v
  let sqHom : kˣ →* kˣ := powMonoidHom 2
  have h2ne : (2 : k) ≠ 0 := two_ne_zero_resField_of_ram hd8 w hram
  have hneg_ne : (-1 : kˣ) ≠ 1 := fun h1 ↦ by
    have := congrArg Units.val h1
    simp only [Units.val_neg, Units.val_one] at this
    exact h2ne (by linear_combination -this)
  have hker : (sqHom.ker : Set kˣ) = {1, -1} := by
    ext u
    simp only [MonoidHom.mem_ker, powMonoidHom_apply, sqHom, SetLike.mem_coe, Set.mem_insert_iff,
      Set.mem_singleton_iff, Units.val_pow_eq_pow_val, Units.ext_iff,
      Units.val_one, Units.val_neg, sq_eq_one_iff]
  have hker_card : Nat.card sqHom.ker = 2 := by
    have hcard_set : ({1, -1} : Set kˣ).ncard = 2 := Set.ncard_pair hneg_ne.symm
    rw [← Nat.card_coe_set_eq, ← hker] at hcard_set
    exact hcard_set
  have hmul : sqHom.range.index * Nat.card sqHom.range = Nat.card kˣ :=
    Subgroup.index_mul_card sqHom.range
  have hiso : Nat.card (kˣ ⧸ sqHom.ker) = Nat.card sqHom.range :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange sqHom).toEquiv
  have hcard_mul : Nat.card sqHom.ker * Nat.card (kˣ ⧸ sqHom.ker) = Nat.card kˣ := by
    rw [mul_comm, ← Subgroup.index_eq_card, Subgroup.index_mul_card]
  have hrange_pos : 0 < Nat.card sqHom.range := Nat.card_pos
  rw [hiso, hker_card] at hcard_mul
  have hmul2 : sqHom.range.index * Nat.card sqHom.range = 2 * Nat.card sqHom.range :=
    hmul.trans hcard_mul.symm
  exact Nat.eq_of_mul_eq_mul_right hrange_pos hmul2

lemma exists_norm_uniformizer {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2) :
    ∃ (π : (New.LocField w)ˣ) (ϖ : (New.LocField (w.below F))ˣ),
      Valued.v (π : New.LocField w) = WithZero.exp (-1) ∧
      New.locMap (quadExtGalAut F d).toRingHom hwσ (π : New.LocField w) = -(π : New.LocField w) ∧
      Valued.v (ϖ : New.LocField (w.below F)) = WithZero.exp (-1) ∧
      New.locMap (algebraMap F (quadExtField F d)) rfl (ϖ : New.LocField (w.below F)) =
        (π : New.LocField w) * New.locMap (quadExtGalAut F d).toRingHom hwσ (π : New.LocField w) := by
  let σ : New.LocField w →+* New.LocField w := New.locMap (quadExtGalAut F d).toRingHom hwσ
  let ι : New.LocField (w.below F) →+* New.LocField w :=
    New.locMap (algebraMap F (quadExtField F d)) rfl
  obtain ⟨π, hπv, hπσ⟩ := exists_anti_uniformizer hd hd8 hσ w hwσ hram
  have hfix : σ (-((π : New.LocField w) ^ 2)) = -((π : New.LocField w) ^ 2) := by
    rw [map_neg, map_pow, hπσ, neg_sq]
  obtain ⟨ϖ₀, hϖ₀⟩ := locMap_fixed_mem_range hd hd8 hσ w hwσ hram hfix
  have hϖv : Valued.v ϖ₀ = WithZero.exp (-1) := by
    have hsq : Valued.v ϖ₀ ^ 2 = (WithZero.exp (-1)) ^ 2 := by
      rw [← v_locMap_ram_eq_sq w hram, hϖ₀, Valuation.map_neg, map_pow, hπv]
    have hϖ0 : Valued.v ϖ₀ ≠ 0 := by
      have hne2 : (WithZero.exp (-1) : WithZero (Multiplicative ℤ)) ^ 2 ≠ 0 :=
        pow_ne_zero 2 WithZero.exp_ne_zero
      exact fun h0 ↦ hne2 (by rw [← hsq, h0, zero_pow two_ne_zero])
    obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp hϖ0
    rw [← hk, WithZero.exp, ← WithZero.coe_pow, ← WithZero.coe_pow, WithZero.coe_inj] at hsq
    have hlog := congrArg Multiplicative.toAdd hsq
    simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hlog
    have hk' : k = Multiplicative.ofAdd (-1) :=
      Multiplicative.toAdd.injective (by simp; omega)
    rw [← hk, hk']
    rfl
  let ϖ : (New.LocField (w.below F))ˣ :=
    Units.mk0 ϖ₀ (Valued.v.zero_iff.not.mp (by rw [hϖv]; exact WithZero.exp_ne_zero))
  refine ⟨π, ϖ, hπv, hπσ, hϖv, ?_⟩
  change ι ϖ₀ = (π : New.LocField w) * σ (π : New.LocField w)
  rw [hϖ₀, hπσ]; ring

lemma localQuadChar_unit_iff_isSquare {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (u : (New.LocField (w.below F))ˣ) (hu : Valued.v (u : New.LocField (w.below F)) = 1) :
    localQuadChar F d w hwσ u = 1 ↔
      IsSquare (IsLocalRing.residue (New.LocInt (w.below F)) ⟨u.1, hu.le⟩) := by
  let v := w.below F
  let σ : New.LocField w →+* New.LocField w := New.locMap (quadExtGalAut F d).toRingHom hwσ
  let ι : New.LocField v →+* New.LocField w :=
    New.locMap (algebraMap F (quadExtField F d)) rfl
  have hnorm_iff : localQuadChar F d w hwσ u = 1 ↔
      ∃ y : (New.LocField w)ˣ, Units.map ι.toMonoidHom u = y * Units.map σ.toMonoidHom y := by
    simp [localQuadChar, ι, σ]
    split_ifs with h <;> simp [h]; norm_num
  rw [hnorm_iff]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨π, ϖ, hπv, hπσ, hϖv, hϖ⟩ := exists_norm_uniformizer hd hd8 hσ w hwσ hram
    obtain ⟨⟨a, b⟩, hy_eq, -⟩ := locMap_basis_decomp hd hd8 hσ w hwσ hram hπv hπσ y.1
    have hy_eq' : y.1 = ι a + ι b * (π : New.LocField w) := hy_eq
    have hy_norm : (y : New.LocField w) * σ (y : New.LocField w) =
        ι (a ^ 2 + b ^ 2 * (ϖ : New.LocField v)) := by
      have hσy : σ (y : New.LocField w) = ι a - ι b * (π : New.LocField w) := by
        rw [hy_eq', map_add, map_mul, locMap_gal_comp_incl, locMap_gal_comp_incl, hπσ]; ring
      rw [hσy, hy_eq']
      have hπ2 : (π : New.LocField w) ^ 2 = -ι (ϖ : New.LocField v) := by
        have hϖ' : ι (ϖ : New.LocField v) = -((π : New.LocField w) ^ 2) := by
          rw [hϖ, hπσ]; ring
        rw [hϖ', neg_neg]
      calc (ι a + ι b * (π : New.LocField w)) * (ι a - ι b * (π : New.LocField w))
          = (ι a) ^ 2 - (ι b) ^ 2 * (π : New.LocField w) ^ 2 := by ring
        _ = (ι a) ^ 2 + (ι b) ^ 2 * ι (ϖ : New.LocField v) := by rw [hπ2]; ring
        _ = ι (a ^ 2 + b ^ 2 * (ϖ : New.LocField v)) := by simp [map_add, map_mul, map_pow]
    have hu_eq : (u : New.LocField v) = a ^ 2 + b ^ 2 * (ϖ : New.LocField v) := by
      apply ι.injective
      have hy_val := congrArg Units.val hy
      change ι (u : New.LocField v) = (y : New.LocField w) * σ (y : New.LocField w) at hy_val
      rw [hy_val, hy_norm]
    have hy_v : Valued.v (y : New.LocField w) = 1 := by
      have hσv : Valued.v (σ (y : New.LocField w)) = Valued.v (y : New.LocField w) :=
        New.v_locMap_eq_of_surjective _ hwσ (quadExtGalAut F d).surjective _
      have hy2 : Valued.v (y : New.LocField w) ^ 2 = 1 := by
        have hy_val := congrArg Units.val hy
        change ι (u : New.LocField v) = (y : New.LocField w) * σ (y : New.LocField w) at hy_val
        calc Valued.v (y : New.LocField w) ^ 2
            = Valued.v (y : New.LocField w) * Valued.v (y : New.LocField w) := pow_two _
          _ = Valued.v (y : New.LocField w) * Valued.v (σ (y : New.LocField w)) := by rw [hσv]
          _ = Valued.v ((y : New.LocField w) * σ (y : New.LocField w)) := (map_mul _ _ _).symm
          _ = Valued.v (ι (u : New.LocField v)) := by rw [← hy_val]
          _ = 1 := by rw [v_locMap_ram_eq_sq w hram, hu, one_pow]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : Valued.v (y : New.LocField w) ^ 2 < 1 := by
          rw [pow_two]; simpa using mul_lt_mul'' hlt hlt
        exact this.ne hy2
      · have : (1 : WithZero (Multiplicative ℤ)) < Valued.v (y : New.LocField w) ^ 2 := by
          rw [pow_two]; simpa using mul_lt_mul'' hgt hgt
        exact this.ne' hy2
    have hab : Valued.v a ≤ 1 ∧ Valued.v b ≤ 1 := by
      rw [← locMap_add_anti_val_le_one w hram hπv a b, ← hy_eq']
      exact hy_v.le
    have hrem : Valued.v ((a ^ 2) - (u : New.LocField v)) < 1 := by
      rw [hu_eq, show a ^ 2 - (a ^ 2 + b ^ 2 * (ϖ : New.LocField v)) =
        -(b ^ 2 * (ϖ : New.LocField v)) by ring, Valuation.map_neg, map_mul, map_pow, hϖv]
      have hb2 : Valued.v b ^ 2 ≤ 1 := by rw [pow_two]; simpa using mul_le_mul' hab.2 hab.2
      calc Valued.v b ^ 2 * WithZero.exp (-1) ≤ 1 * WithZero.exp (-1) :=
            mul_le_mul_of_nonneg_right hb2 zero_le
        _ = WithZero.exp (-1) := one_mul _
        _ < 1 := WithZero.exp_lt_one_iff.mpr (by omega)
    let a₀ : New.LocInt v := ⟨a, hab.1⟩
    refine ⟨IsLocalRing.residue (New.LocInt v) a₀, ?_⟩
    rw [← sq, ← sub_eq_zero, ← map_pow, ← map_sub, IsLocalRing.residue_eq_zero_iff]
    refine (Valued.v (R := New.LocField v)).mem_maximalIdeal_iff.mpr ?_
    change Valued.v ((u : New.LocField v) - a ^ 2) < 1
    rw [Valuation.map_sub_swap]
    exact hrem
  · rintro ⟨r₀, hr₀⟩
    obtain ⟨x₀, hx₀_res⟩ := IsLocalRing.residue_surjective r₀
    have hr₀_ne : r₀ ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hr₀
      have hu_mem := (IsLocalRing.residue_eq_zero_iff _).mp hr₀
      exact ((Valued.v (R := New.LocField v)).mem_maximalIdeal_iff.mp hu_mem).ne hu
    have hx₀_v : Valued.v (x₀ : New.LocField v) = 1 := by
      refine le_antisymm x₀.2 (not_lt.mp fun hlt ↦ hr₀_ne ?_)
      rw [← hx₀_res, IsLocalRing.residue_eq_zero_iff]
      exact (Valued.v (R := New.LocField v)).mem_maximalIdeal_iff.mpr hlt
    have hsub_lt : Valued.v ((x₀ : New.LocField v) ^ 2 - (u : New.LocField v)) <
        Valued.v (4 : New.LocField v) := by
      have h4v : Valued.v (4 : New.LocField v) = 1 := by
        rw [show (4 : New.LocField v) = 2 ^ 2 by norm_num, map_pow,
          v_two_eq_one_of_ram hd8 w hram, one_pow]
      rw [h4v]
      have hsub_res : IsLocalRing.residue (New.LocInt v)
          (x₀ ^ 2 - ⟨u.1, hu.le⟩) = 0 := by
        rw [map_sub, map_pow, hx₀_res, hr₀, sq, sub_self]
      exact (Valued.v (R := New.LocField v)).mem_maximalIdeal_iff.mp
        ((IsLocalRing.residue_eq_zero_iff _).mp hsub_res)
    obtain ⟨x, hx_sq, _⟩ := hensel_sq_locField v hx₀_v hsub_lt
    have hx_ne : x ≠ 0 := fun h0 ↦ u.ne_zero (by rw [← hx_sq, h0, zero_pow two_ne_zero])
    let y : (New.LocField w)ˣ := Units.map ι.toMonoidHom (Units.mk0 x hx_ne)
    refine ⟨y, Units.ext ?_⟩
    change ι u.1 = ι x * σ (ι x)
    rw [locMap_gal_comp_incl, ← map_mul, ← sq, hx_sq]

lemma localQuadChar_mul {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (x y : (New.LocField (w.below F))ˣ) :
    localQuadChar F d w hwσ (x * y) =
      localQuadChar F d w hwσ x * localQuadChar F d w hwσ y := by
  let v := w.below F
  let σ : New.LocField w →+* New.LocField w := New.locMap (quadExtGalAut F d).toRingHom hwσ
  let ι : New.LocField v →+* New.LocField w :=
    New.locMap (algebraMap F (quadExtField F d)) rfl
  obtain ⟨π, ϖ, -, -, hϖv, hϖ⟩ := exists_norm_uniformizer hd hd8 hσ w hwσ hram
  let H : Subgroup (New.LocField v)ˣ :=
    { carrier := {z | ∃ q : (New.LocField w)ˣ, Units.map ι.toMonoidHom z = q * Units.map σ.toMonoidHom q}
      one_mem' := ⟨1, by simp⟩
      mul_mem' := fun {a b} ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ ↦
        ⟨q₁ * q₂, by simp only [map_mul, h₁, h₂]; exact mul_mul_mul_comm _ _ _ _⟩
      inv_mem' := fun {a} ⟨q, h⟩ ↦
        ⟨q⁻¹, by simp only [map_inv, h, mul_inv_rev]; exact mul_comm _ _⟩ }
  have hchar (z : (New.LocField v)ˣ) : localQuadChar F d w hwσ z = if z ∈ H then 1 else -1 := rfl
  have hH2 : ∀ a b : (New.LocField v)ˣ, a * b ∈ H ↔ (a ∈ H ↔ b ∈ H) := by
    have hunit (u : (New.LocField v)ˣ) (hu : Valued.v (u : New.LocField v) = 1) :
        u ∈ H ↔ (Units.map (IsLocalRing.residue (New.LocInt v)).toMonoidHom
          ⟨⟨u.1, hu.le⟩, ⟨u⁻¹.1, (by rw [Units.val_inv_eq_inv_val, map_inv₀, hu, inv_one] :
            Valued.v u⁻¹.1 ≤ 1)⟩, Subtype.ext u.mul_inv, Subtype.ext u.inv_mul⟩) ∈
            (powMonoidHom 2 : (New.ResField v)ˣ →* (New.ResField v)ˣ).range := by
      have h1 := localQuadChar_unit_iff_isSquare hd hd8 hσ w hwσ hram u hu
      have h2 : localQuadChar F d w hwσ u = 1 ↔ u ∈ H := by
        rw [hchar]; split_ifs with h <;> simp [h]; norm_num
      rw [h2] at h1
      rw [h1]
      constructor
      · rintro ⟨r₀, hr₀⟩
        have hr₀_ne : r₀ ≠ 0 := fun h0 ↦ by
          rw [h0, mul_zero] at hr₀
          have hu_mem := (IsLocalRing.residue_eq_zero_iff _).mp hr₀
          exact ((Valued.v (R := New.LocField v)).mem_maximalIdeal_iff.mp hu_mem).ne hu
        refine ⟨Units.mk0 r₀ hr₀_ne, Units.ext ?_⟩
        simpa [powMonoidHom_apply, sq] using hr₀.symm
      · rintro ⟨r₀, hr₀⟩
        refine ⟨r₀.1, ?_⟩
        have := congrArg Units.val hr₀
        simpa [powMonoidHom_apply, sq] using this.symm
    have hex (z : (New.LocField v)ˣ) :
        ∃ (u : (New.LocField v)ˣ) (hu : Valued.v (u : New.LocField v) = 1) (k : ℤ),
          z = u * ϖ ^ k ∧ (z ∈ H ↔ u ∈ H) := by
      have hz0 : Valued.v (z : New.LocField v) ≠ 0 := Valued.v.zero_iff.not.mpr z.ne_zero
      obtain ⟨kz, hkz⟩ := WithZero.ne_zero_iff_exists.mp hz0
      let k : ℤ := Multiplicative.toAdd kz
      let u := z * ϖ ^ k
      have hu : Valued.v (u : New.LocField v) = 1 := by
        rw [Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀, hϖv, ← hkz, WithZero.exp,
          ← WithZero.coe_zpow, ← WithZero.coe_mul, ← WithZero.coe_one, WithZero.coe_inj]
        exact Multiplicative.toAdd.injective (by simp [k, toAdd_mul, toAdd_zpow, toAdd_ofAdd])
      have hϖ_mem : ϖ ∈ H := ⟨π, Units.ext hϖ⟩
      refine ⟨u, hu, -k, ?_, ?_⟩
      · simp [u, mul_assoc]
      · constructor
        · intro hz; exact H.mul_mem hz (H.zpow_mem hϖ_mem k)
        · intro hu_mem
          have hz_eq : z = u * ϖ ^ (-k) := by simp [u, mul_assoc]
          exact hz_eq ▸ H.mul_mem hu_mem (H.zpow_mem hϖ_mem (-k))
    intro a b
    obtain ⟨ua, hua, ka, ha_eq, haH⟩ := hex a
    obtain ⟨ub, hub, kb, hb_eq, hbH⟩ := hex b
    have hab_v : Valued.v ((ua * ub : (New.LocField v)ˣ) : New.LocField v) = 1 := by
      rw [Units.val_mul, map_mul, hua, hub, mul_one]
    have hϖ_mem : ϖ ∈ H := ⟨π, Units.ext hϖ⟩
    have habH : a * b ∈ H ↔ ua * ub ∈ H := by
      rw [ha_eq, hb_eq]
      have hrew : (ua * ϖ ^ ka) * (ub * ϖ ^ kb) = (ua * ub) * ϖ ^ (ka + kb) := by
        rw [zpow_add]; ac_rfl
      rw [hrew]
      constructor
      · intro h
        have hi := H.mul_mem h (H.zpow_mem hϖ_mem (-(ka + kb)))
        simpa [mul_assoc, ← zpow_add] using hi
      · intro h; exact H.mul_mem h (H.zpow_mem hϖ_mem (ka + kb))
    rw [habH, haH, hbH, hunit ua hua, hunit ub hub, hunit (ua * ub) hab_v]
    have hprod_res :
        Units.map (IsLocalRing.residue (New.LocInt v)).toMonoidHom
            ⟨⟨(ua * ub).1, hab_v.le⟩, ⟨(ua * ub)⁻¹.1,
              (by rw [Units.val_inv_eq_inv_val, map_inv₀, hab_v, inv_one] : Valued.v (ua * ub)⁻¹.1 ≤ 1)⟩,
              Subtype.ext (ua * ub).mul_inv, Subtype.ext (ua * ub).inv_mul⟩ =
          Units.map (IsLocalRing.residue (New.LocInt v)).toMonoidHom
            ⟨⟨ua.1, hua.le⟩, ⟨ua⁻¹.1,
              (by rw [Units.val_inv_eq_inv_val, map_inv₀, hua, inv_one] : Valued.v ua⁻¹.1 ≤ 1)⟩,
              Subtype.ext ua.mul_inv, Subtype.ext ua.inv_mul⟩ *
          Units.map (IsLocalRing.residue (New.LocInt v)).toMonoidHom
            ⟨⟨ub.1, hub.le⟩, ⟨ub⁻¹.1,
              (by rw [Units.val_inv_eq_inv_val, map_inv₀, hub, inv_one] : Valued.v ub⁻¹.1 ≤ 1)⟩,
              Subtype.ext ub.mul_inv, Subtype.ext ub.inv_mul⟩ := by
      ext
      simp only [Units.coe_map, Units.val_mul, ← map_mul]
      rfl
    rw [hprod_res]
    exact mem_index_two_mul_iff (resField_sq_index_two hd8 w hram) _ _
  rw [hchar (x * y), hchar x, hchar y, hH2 x y]
  by_cases hx : x ∈ H <;> by_cases hy : y ∈ H <;> simp [hx, hy]

lemma localQuadChar_sq {d : ℕ} (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (x : (New.LocField (w.below F))ˣ) :
    localQuadChar F d w hwσ x = 1 ∨ localQuadChar F d w hwσ x = -1 := by
  simp only [localQuadChar]; split_ifs <;> simp

lemma localQuadChar_one_add_lt {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    {u : (New.LocField (w.below F))ˣ} (hlt : Valued.v ((u : New.LocField (w.below F)) - 1) < 1) :
    localQuadChar F d w hwσ u = 1 := by
  have hu : Valued.v (u : New.LocField (w.below F)) = 1 := by
    rw [show (u : New.LocField (w.below F)) = 1 + ((u : New.LocField (w.below F)) - 1) by ring,
      Valued.v.map_add_of_distinct_val (by rw [Valuation.map_one]; exact hlt.ne'), Valuation.map_one]
    exact max_eq_left hlt.le
  rw [localQuadChar_unit_iff_isSquare hd hd8 hσ w hwσ hram u hu]
  have hres1 : IsLocalRing.residue (New.LocInt (w.below F)) ⟨u.1, hu.le⟩ = 1 := by
    rw [← sub_eq_zero, ← map_one (IsLocalRing.residue (New.LocInt (w.below F))), ← map_sub,
      IsLocalRing.residue_eq_zero_iff]
    exact (Valued.v (R := New.LocField (w.below F))).mem_maximalIdeal_iff.mpr hlt
  rw [hres1]; exact ⟨1, (one_mul 1).symm⟩

lemma localQuadChar_ne_one_exists {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2) :
    ∃ u : (New.LocField (w.below F))ˣ,
      Valued.v (u : New.LocField (w.below F)) = 1 ∧ localQuadChar F d w hwσ u = -1 := by
  let v := w.below F
  have hidx := resField_sq_index_two hd8 w hram
  let sqHom := (powMonoidHom 2 : (New.ResField v)ˣ →* (New.ResField v)ˣ)
  have hne_top : sqHom.range ≠ ⊤ := fun htop ↦ by
    rw [htop, Subgroup.index_top] at hidx; omega
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : (New.ResField v)ˣ, r₀ ∉ sqHom.range := by
    by_contra! h
    exact hne_top (eq_top_iff.mpr fun x _ ↦ h x)
  obtain ⟨x₀, hx₀⟩ := IsLocalRing.residue_surjective r₀.1
  have hx₀_v : Valued.v (x₀ : New.LocField v) = 1 := by
    refine le_antisymm x₀.2 (not_lt.mp fun hlt ↦ r₀.ne_zero ?_)
    rw [← hx₀, IsLocalRing.residue_eq_zero_iff]
    exact (Valued.v (R := New.LocField v)).mem_maximalIdeal_iff.mpr hlt
  have hx₀_ne : (x₀ : New.LocField v) ≠ 0 :=
    Valued.v.zero_iff.not.mp (by rw [hx₀_v]; exact one_ne_zero)
  let u : (New.LocField v)ˣ := Units.mk0 x₀.1 hx₀_ne
  refine ⟨u, hx₀_v, ?_⟩
  rcases localQuadChar_sq w hwσ u with h1 | hm1
  · exfalso
    rw [localQuadChar_unit_iff_isSquare hd hd8 hσ w hwσ hram u hx₀_v] at h1
    obtain ⟨s, hs⟩ := h1
    have hs_eq : r₀.1 = s * s := by rw [← hx₀]; exact hs
    have hs_ne : s ≠ 0 := fun h0 ↦ r₀.ne_zero (by rw [hs_eq, h0, zero_mul])
    refine hr₀ ⟨Units.mk0 s hs_ne, Units.ext ?_⟩
    change s ^ 2 = r₀.1
    rw [pow_two, hs_eq]
  · exact hm1

end LocalRamHelpers

end Lib.HilbertGalois.QBCR
