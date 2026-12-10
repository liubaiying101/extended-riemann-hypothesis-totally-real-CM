module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP02
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP32
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP45
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP47
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCR

section BaseCaseMatching
open scoped Pointwise
variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

noncomputable def wBallQuotEquiv {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    {π : (New.LocField w)ˣ} (hπv : Valued.v (π : New.LocField w) = WithZero.exp (-1))
    (hπσ : New.locMap (quadExtGalAut F d).toRingHom hwσ (π : New.LocField w) = -(π : New.LocField w))
    (ℓ : ℕ) :
    let v := w.below F
    let B₀_w := locIntBallSubgroup w 0
    let B₀_v := locIntBallSubgroup v 0
    (B₀_w ⧸ (locIntBallSubgroup w (ℓ : ℤ)).addSubgroupOf B₀_w) ≃
      (B₀_v ⧸ (locIntBallSubgroup v (((ℓ + 1) / 2 : ℕ) : ℤ)).addSubgroupOf B₀_v) ×
      (B₀_v ⧸ (locIntBallSubgroup v ((ℓ / 2 : ℕ) : ℤ)).addSubgroupOf B₀_v) := by
  intro v B₀_w B₀_v
  let ι : New.LocField v →+* New.LocField w := New.locMap (algebraMap F (quadExtField F d)) rfl
  let Bℓ_w := (locIntBallSubgroup w (ℓ : ℤ)).addSubgroupOf B₀_w
  let BM_v := (locIntBallSubgroup v (((ℓ + 1) / 2 : ℕ) : ℤ)).addSubgroupOf B₀_v
  let BN_v := (locIntBallSubgroup v ((ℓ / 2 : ℕ) : ℤ)).addSubgroupOf B₀_v
  have hle_iff (a b : New.LocField v) (m : ℕ) :
      Valued.v (ι a + ι b * (π : New.LocField w)) ≤ WithZero.exp (-(m : ℤ)) ↔
        Valued.v a ≤ WithZero.exp (-(((m + 1) / 2 : ℕ) : ℤ)) ∧
        Valued.v b ≤ WithZero.exp (-((m / 2 : ℕ) : ℤ)) := by
    rw [v_locMap_add_anti w hram hπv a b, max_le_iff]
    constructor <;> rintro ⟨ha, hb⟩
    · refine ⟨?_, ?_⟩
      · by_cases ha0 : a = 0
        · simp [ha0, WithZero.exp_pos.le]
        · obtain ⟨r, hr⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr ha0)
          rw [← hr, WithZero.exp, ← WithZero.coe_pow, WithZero.coe_le_coe] at ha
          have hlog := Multiplicative.toAdd_le.mpr ha
          simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hlog
          rw [← hr, WithZero.exp, WithZero.coe_le_coe]
          exact Multiplicative.toAdd_le.mp (by simp; omega)
      · by_cases hb0 : b = 0
        · simp [hb0, WithZero.exp_pos.le]
        · obtain ⟨r, hr⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr hb0)
          rw [← hr, ← WithZero.coe_pow] at hb
          simp only [WithZero.exp] at hb
          rw [← WithZero.coe_mul, WithZero.coe_le_coe] at hb
          have hlog := Multiplicative.toAdd_le.mpr hb
          simp only [toAdd_mul, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hlog
          rw [← hr, WithZero.exp, WithZero.coe_le_coe]
          exact Multiplicative.toAdd_le.mp (by simp; omega)
    · refine ⟨?_, ?_⟩
      · calc Valued.v a ^ 2 ≤ (WithZero.exp (-(((m + 1) / 2 : ℕ) : ℤ))) ^ 2 := pow_le_pow_left' ha 2
          _ = WithZero.exp (2 • (-(((m + 1) / 2 : ℕ) : ℤ))) := by
              simp only [WithZero.exp]; rw [← WithZero.coe_pow]; rfl
          _ ≤ WithZero.exp (-(m : ℤ)) := WithZero.exp_le_exp.mpr (by simp; omega)
      · calc Valued.v b ^ 2 * WithZero.exp (-1)
            ≤ (WithZero.exp (-((m / 2 : ℕ) : ℤ))) ^ 2 * WithZero.exp (-1) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left' hb 2) WithZero.exp_pos.le
          _ = WithZero.exp (2 • (-((m / 2 : ℕ) : ℤ)) + (-1)) := by
              simp only [WithZero.exp]; rw [← WithZero.coe_pow, ← WithZero.coe_mul]; rfl
          _ ≤ WithZero.exp (-(m : ℤ)) := WithZero.exp_le_exp.mpr (by simp; omega)
  have hle0 (a b : New.LocField v) :
      Valued.v (ι a + ι b * (π : New.LocField w)) ≤ 1 ↔ Valued.v a ≤ 1 ∧ Valued.v b ≤ 1 := by
    simpa using hle_iff a b 0
  let decomp (x : New.LocField w) : New.LocField v × New.LocField v :=
    (locMap_basis_decomp hd hd8 hσ w hwσ hram hπv hπσ x).choose
  have hdecomp (x : New.LocField w) : x = ι (decomp x).1 + ι (decomp x).2 * (π : New.LocField w) :=
    (locMap_basis_decomp hd hd8 hσ w hwσ hram hπv hπσ x).choose_spec.1
  have hdecomp_add (x y : New.LocField w) :
      decomp (x + y) = (decomp x + decomp y) := by
    have heq := (locMap_basis_decomp hd hd8 hσ w hwσ hram hπv hπσ (x + y)).choose_spec.2
      ((decomp x).1 + (decomp y).1, (decomp x).2 + (decomp y).2) (by
        dsimp only; rw [map_add, map_add, add_mul]; conv_lhs => rw [hdecomp x, hdecomp y]
        dsimp only [ι]; ring)
    exact Prod.ext (congrArg Prod.fst heq.symm) (congrArg Prod.snd heq.symm)
  let φ : B₀_w →+ (B₀_v ⧸ BM_v) × (B₀_v ⧸ BN_v) :=
    { toFun := fun x ↦
        have h0 := (hle0 (decomp x.1).1 (decomp x.1).2).mp (by
          rw [← hdecomp x.1]; exact (mem_locIntBallSubgroup_zero w).mp x.2)
        (QuotientAddGroup.mk ⟨(decomp x.1).1, (mem_locIntBallSubgroup_zero v).mpr h0.1⟩,
         QuotientAddGroup.mk ⟨(decomp x.1).2, (mem_locIntBallSubgroup_zero v).mpr h0.2⟩)
      map_zero' := by
        have hz : decomp 0 = (0, 0) :=
          ((locMap_basis_decomp hd hd8 hσ w hwσ hram hπv hπσ 0).choose_spec.2 (0, 0)
            (by simp)).symm
        refine Prod.ext ?_ ?_
        · change QuotientAddGroup.mk (⟨(decomp 0).1, _⟩ : B₀_v) = 0
          rw [← QuotientAddGroup.mk_zero]; congr 1; apply Subtype.ext; exact congrArg Prod.fst hz
        · change QuotientAddGroup.mk (⟨(decomp 0).2, _⟩ : B₀_v) = 0
          rw [← QuotientAddGroup.mk_zero]; congr 1; apply Subtype.ext; exact congrArg Prod.snd hz
      map_add' := fun x y ↦ by
        have hx0 := (hle0 (decomp x.1).1 (decomp x.1).2).mp (by
          rw [← hdecomp x.1]; exact (mem_locIntBallSubgroup_zero w).mp x.2)
        have hy0 := (hle0 (decomp y.1).1 (decomp y.1).2).mp (by
          rw [← hdecomp y.1]; exact (mem_locIntBallSubgroup_zero w).mp y.2)
        have hxy0 := (hle0 (decomp (x + y).1).1 (decomp (x + y).1).2).mp (by
          rw [← hdecomp (x + y).1]; exact (mem_locIntBallSubgroup_zero w).mp (x + y).2)
        have h1 : (⟨(decomp (x + y).1).1, (mem_locIntBallSubgroup_zero v).mpr hxy0.1⟩ : B₀_v) =
            ⟨(decomp x.1).1, (mem_locIntBallSubgroup_zero v).mpr hx0.1⟩ +
            ⟨(decomp y.1).1, (mem_locIntBallSubgroup_zero v).mpr hy0.1⟩ :=
          Subtype.ext (congrArg Prod.fst (hdecomp_add x.1 y.1))
        have h2 : (⟨(decomp (x + y).1).2, (mem_locIntBallSubgroup_zero v).mpr hxy0.2⟩ : B₀_v) =
            ⟨(decomp x.1).2, (mem_locIntBallSubgroup_zero v).mpr hx0.2⟩ +
            ⟨(decomp y.1).2, (mem_locIntBallSubgroup_zero v).mpr hy0.2⟩ :=
          Subtype.ext (congrArg Prod.snd (hdecomp_add x.1 y.1))
        refine Prod.ext ?_ ?_
        · change QuotientAddGroup.mk (⟨(decomp (x + y).1).1, _⟩ : B₀_v) =
            QuotientAddGroup.mk (⟨(decomp x.1).1, _⟩ : B₀_v) +
            QuotientAddGroup.mk (⟨(decomp y.1).1, _⟩ : B₀_v)
          rw [h1, QuotientAddGroup.mk_add]
        · change QuotientAddGroup.mk (⟨(decomp (x + y).1).2, _⟩ : B₀_v) =
            QuotientAddGroup.mk (⟨(decomp x.1).2, _⟩ : B₀_v) +
            QuotientAddGroup.mk (⟨(decomp y.1).2, _⟩ : B₀_v)
          rw [h2, QuotientAddGroup.mk_add] }
  have hker : φ.ker = Bℓ_w := by
    ext x
    rw [AddMonoidHom.mem_ker, Prod.ext_iff]
    change QuotientAddGroup.mk _ = 0 ∧ QuotientAddGroup.mk _ = 0 ↔ x ∈ Bℓ_w
    rw [QuotientAddGroup.eq_zero_iff, QuotientAddGroup.eq_zero_iff]
    simp only [BM_v, BN_v, Bℓ_w, AddSubgroup.mem_addSubgroupOf, mem_locIntBallSubgroup]
    rw [← hle_iff (decomp x.1).1 (decomp x.1).2 ℓ, ← hdecomp x.1]
  have hsurj : Function.Surjective φ := by
    rintro ⟨qa, qb⟩
    have h0 : Valued.v (ι qa.out.1 + ι qb.out.1 * (π : New.LocField w)) ≤ 1 :=
      (hle0 qa.out.1 qb.out.1).mpr
        ⟨(mem_locIntBallSubgroup_zero v).mp qa.out.2, (mem_locIntBallSubgroup_zero v).mp qb.out.2⟩
    refine ⟨⟨ι qa.out.1 + ι qb.out.1 * (π : New.LocField w), (mem_locIntBallSubgroup_zero w).mpr h0⟩, ?_⟩
    have hd_eq : decomp (ι qa.out.1 + ι qb.out.1 * (π : New.LocField w)) = (qa.out.1, qb.out.1) :=
      ((locMap_basis_decomp hd hd8 hσ w hwσ hram hπv hπσ _).choose_spec.2 (qa.out.1, qb.out.1) rfl).symm
    have hqa : (decomp (ι qa.out.1 + ι qb.out.1 * (π : New.LocField w))).1 = qa.out.1 :=
      congrArg Prod.fst hd_eq
    have hqb : (decomp (ι qa.out.1 + ι qb.out.1 * (π : New.LocField w))).2 = qb.out.1 :=
      congrArg Prod.snd hd_eq
    refine Prod.ext ?_ ?_
    · change QuotientAddGroup.mk ⟨(decomp _).1, _⟩ = qa
      have : (⟨(decomp (ι qa.out.1 + ι qb.out.1 * (π : New.LocField w))).1,
          (mem_locIntBallSubgroup_zero v).mpr (by rw [hqa]; exact (mem_locIntBallSubgroup_zero v).mp qa.out.2)⟩ :
          B₀_v) = qa.out := Subtype.ext hqa
      rw [this]; exact Quotient.out_eq' qa
    · change QuotientAddGroup.mk ⟨(decomp _).2, _⟩ = qb
      have : (⟨(decomp (ι qa.out.1 + ι qb.out.1 * (π : New.LocField w))).2,
          (mem_locIntBallSubgroup_zero v).mpr (by rw [hqb]; exact (mem_locIntBallSubgroup_zero v).mp qb.out.2)⟩ :
          B₀_v) = qb.out := Subtype.ext hqb
      rw [this]; exact Quotient.out_eq' qb
  exact ((QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj).symm.trans
    (QuotientAddGroup.quotientAddEquivOfEq hker)).symm.toEquiv

lemma card_sq_lift_mod {d : ℕ} (_hd : 0 < d) (hd8 : d % 8 = 1)
    (_hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (_hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    {m₁ m₂ : ℕ} (hm1 : 1 ≤ m₁) (hm12 : m₁ ≤ m₂)
    {c : New.LocField (w.below F)} (hc1 : Valued.v c = 1)
    (hc_sq : IsSquare (IsLocalRing.residue (New.LocInt (w.below F)) ⟨c, hc1.le⟩)) :
    let v := w.below F
    let B₀ := locIntBallSubgroup v 0
    let Bm₂ := (locIntBallSubgroup v (m₂ : ℤ)).addSubgroupOf B₀
    Nat.card {x : B₀ ⧸ Bm₂ // Valued.v (x.out.1 ^ 2 - c) ≤ WithZero.exp (-(m₁ : ℤ))} =
      2 * v.q ^ (m₂ - m₁) := by
  intro v B₀ Bm₂
  have h2v : Valued.v (2 : New.LocField v) = 1 := v_two_eq_one_of_ram hd8 w hram
  obtain ⟨r_res, hr_res⟩ := hc_sq
  have hr_ne : r_res ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hr_res
    have hc_mem := (IsLocalRing.residue_eq_zero_iff _).mp hr_res
    exact ((Valued.v (R := New.LocField v)).mem_maximalIdeal_iff.mp hc_mem).ne hc1
  obtain ⟨x₀, hx₀⟩ := IsLocalRing.residue_surjective r_res
  have hx₀_v : Valued.v (x₀ : New.LocField v) = 1 := by
    by_contra! hne
    have hlt : Valued.v (x₀ : New.LocField v) < 1 := lt_of_le_of_ne x₀.2 hne
    exact hr_ne (hx₀ ▸ (IsLocalRing.residue_eq_zero_iff x₀).mpr
      ((Valued.v (R := New.LocField v)).mem_maximalIdeal_iff.mpr hlt))
  have hsub_lt : Valued.v ((x₀ : New.LocField v) ^ 2 - c) < Valued.v (4 : New.LocField v) := by
    have h4v : Valued.v (4 : New.LocField v) = 1 := by
      rw [show (4 : New.LocField v) = 2 ^ 2 by norm_num, map_pow, h2v, one_pow]
    rw [h4v]
    have hsub_res : IsLocalRing.residue (New.LocInt v) (x₀ ^ 2 - ⟨c, hc1.le⟩) = 0 := by
      rw [map_sub, map_pow, hx₀, hr_res, sq, sub_self]
    exact (Valued.v (R := New.LocField v)).mem_maximalIdeal_iff.mp
      ((IsLocalRing.residue_eq_zero_iff _).mp hsub_res)
  obtain ⟨r₀, hr₀_sq, _⟩ := hensel_sq_locField v hx₀_v hsub_lt
  have hr₀_v : Valued.v r₀ = 1 := by
    have hsq : Valued.v r₀ ^ 2 = 1 := by rw [← map_pow, hr₀_sq, hc1]
    by_contra! hne1
    rcases lt_or_gt_of_ne hne1 with hlt | hgt
    · exact (pow_lt_one₀ zero_le hlt two_ne_zero).ne hsq
    · exact (one_lt_pow₀ hgt two_ne_zero).ne' hsq
  have h2r₀_v : Valued.v (2 * r₀) = 1 := by rw [map_mul, h2v, hr₀_v, mul_one]
  have hsq_iff (z : New.LocField v) (hz : Valued.v z ≤ 1) :
      Valued.v (z ^ 2 - c) ≤ WithZero.exp (-(m₁ : ℤ)) ↔
        (Valued.v (z - r₀) ≤ WithZero.exp (-(m₁ : ℤ)) ∨
         Valued.v (z + r₀) ≤ WithZero.exp (-(m₁ : ℤ))) := by
    rw [← hr₀_sq, show z ^ 2 - r₀ ^ 2 = (z - r₀) * (z + r₀) by ring, map_mul]
    have hsum_ge : max (Valued.v (z - r₀)) (Valued.v (z + r₀)) = 1 := by
      have hle1 : max (Valued.v (z - r₀)) (Valued.v (z + r₀)) ≤ 1 :=
        max_le ((Valuation.map_sub _ _ _).trans (max_le hz hr₀_v.le))
          ((Valuation.map_add _ _ _).trans (max_le hz hr₀_v.le))
      have hge1 : 1 ≤ max (Valued.v (z - r₀)) (Valued.v (z + r₀)) := by
        calc (1 : WithZero (Multiplicative ℤ)) = Valued.v (2 * r₀) := h2r₀_v.symm
          _ = Valued.v ((z + r₀) - (z - r₀)) := by congr 1; ring
          _ ≤ max (Valued.v (z + r₀)) (Valued.v (z - r₀)) := Valuation.map_sub _ _ _
          _ = max (Valued.v (z - r₀)) (Valued.v (z + r₀)) := max_comm _ _
      exact le_antisymm hle1 hge1
    constructor
    · intro hmul
      by_cases h1 : Valued.v (z - r₀) = 1
      · right
        rw [h1, one_mul] at hmul; exact hmul
      · have hlt1 : Valued.v (z - r₀) < 1 :=
          lt_of_le_of_ne ((Valuation.map_sub _ _ _).trans (max_le hz hr₀_v.le)) h1
        have h2 : Valued.v (z + r₀) = 1 := by
          rcases max_choice (Valued.v (z - r₀)) (Valued.v (z + r₀)) with hl | hr
          · rw [hl] at hsum_ge; exact absurd hsum_ge h1
          · rw [← hr, hsum_ge]
        left
        rw [h2, mul_one] at hmul; exact hmul
    · rintro (hl | hr)
      · calc Valued.v (z - r₀) * Valued.v (z + r₀)
            ≤ WithZero.exp (-(m₁ : ℤ)) * 1 :=
              mul_le_mul' hl ((Valuation.map_add _ _ _).trans (max_le hz hr₀_v.le))
          _ = WithZero.exp (-(m₁ : ℤ)) := mul_one _
      · calc Valued.v (z - r₀) * Valued.v (z + r₀)
            ≤ 1 * WithZero.exp (-(m₁ : ℤ)) :=
              mul_le_mul' ((Valuation.map_sub _ _ _).trans (max_le hz hr₀_v.le)) hr
          _ = WithZero.exp (-(m₁ : ℤ)) := one_mul _
  have hdisj (z : New.LocField v) :
      ¬ (Valued.v (z - r₀) ≤ WithZero.exp (-(m₁ : ℤ)) ∧
         Valued.v (z + r₀) ≤ WithZero.exp (-(m₁ : ℤ))) := by
    rintro ⟨hl, hr⟩
    have hbad : (1 : WithZero (Multiplicative ℤ)) ≤ WithZero.exp (-(m₁ : ℤ)) := by
      calc (1 : WithZero (Multiplicative ℤ)) = Valued.v (2 * r₀) := h2r₀_v.symm
        _ = Valued.v ((z + r₀) - (z - r₀)) := by congr 1; ring
        _ ≤ max (Valued.v (z + r₀)) (Valued.v (z - r₀)) := Valuation.map_sub _ _ _
        _ ≤ WithZero.exp (-(m₁ : ℤ)) := max_le hr hl
    rw [WithZero.one_le_exp_iff] at hbad; omega
  let S_sub := {x : B₀ ⧸ Bm₂ // Valued.v (x.out.1 - r₀) ≤ WithZero.exp (-(m₁ : ℤ))}
  let S_add := {x : B₀ ⧸ Bm₂ // Valued.v (x.out.1 + r₀) ≤ WithZero.exp (-(m₁ : ℤ))}
  let S_zero := {x : B₀ ⧸ Bm₂ // Valued.v x.out.1 ≤ WithZero.exp (-(m₁ : ℤ))}
  let _ : DecidablePred (fun x : B₀ ⧸ Bm₂ ↦ Valued.v (x.out.1 - r₀) ≤ WithZero.exp (-(m₁ : ℤ))) :=
    Classical.decPred _
  let e_sum : {x : B₀ ⧸ Bm₂ // Valued.v (x.out.1 ^ 2 - c) ≤ WithZero.exp (-(m₁ : ℤ))} ≃
      S_sub ⊕ S_add :=
    { toFun := fun x ↦
        if h : Valued.v (x.1.out.1 - r₀) ≤ WithZero.exp (-(m₁ : ℤ))
        then Sum.inl ⟨x.1, h⟩
        else Sum.inr ⟨x.1, ((hsq_iff x.1.out.1 ((mem_locIntBallSubgroup_zero v).mp x.1.out.2)).mp x.2).resolve_left h⟩
      invFun := Sum.elim
        (fun x ↦ ⟨x.1, (hsq_iff x.1.out.1 ((mem_locIntBallSubgroup_zero v).mp x.1.out.2)).mpr (Or.inl x.2)⟩)
        (fun x ↦ ⟨x.1, (hsq_iff x.1.out.1 ((mem_locIntBallSubgroup_zero v).mp x.1.out.2)).mpr (Or.inr x.2)⟩)
      left_inv := fun x ↦ by
        dsimp only; split_ifs with h <;> rfl
      right_inv := by
        rintro (x | x)
        · dsimp only [Sum.elim]; split_ifs with h
          · rfl
          · exact absurd x.2 h
        · dsimp only [Sum.elim]; split_ifs with h
          · exact absurd ⟨h, x.2⟩ (hdisj x.1.out.1)
          · rfl }
  let r_el : B₀ := ⟨r₀, (mem_locIntBallSubgroup_zero v).mpr hr₀_v.le⟩
  let q_r : B₀ ⧸ Bm₂ := QuotientAddGroup.mk r_el
  have hshift_diff (x : B₀ ⧸ Bm₂) (s : B₀ ⧸ Bm₂) :
      Valued.v ((x + s).out.1 - (x.out.1 + s.out.1)) ≤ WithZero.exp (-(m₂ : ℤ)) := by
    have hsum_eq : QuotientAddGroup.mk (x.out + s.out : B₀) = x + s := by
      change QuotientAddGroup.mk x.out + QuotientAddGroup.mk s.out = x + s
      rw [show QuotientAddGroup.mk x.out = Quotient.mk'' x.out from rfl,
        show QuotientAddGroup.mk s.out = Quotient.mk'' s.out from rfl,
        Quotient.out_eq', Quotient.out_eq']
    have h2 : Valued.v (-(x + s).out.1 + (x.out.1 + s.out.1)) ≤ WithZero.exp (-(m₂ : ℤ)) := by
      have hrel := QuotientAddGroup.eq.mp ((Quotient.out_eq' (x + s)).trans hsum_eq.symm)
      rw [AddSubgroup.mem_addSubgroupOf, mem_locIntBallSubgroup,
        AddSubgroup.coe_add, AddSubgroup.coe_neg, AddSubgroup.coe_add] at hrel
      exact hrel
    rw [show (x + s).out.1 - (x.out.1 + s.out.1) = -(-(x + s).out.1 + (x.out.1 + s.out.1)) by ring,
      Valuation.map_neg]
    exact h2
  have hqr_diff : Valued.v (q_r.out.1 - r₀) ≤ WithZero.exp (-(m₂ : ℤ)) := by
    have h1 := QuotientAddGroup.eq.mp (Quotient.out_eq' q_r)
    rw [AddSubgroup.mem_addSubgroupOf, mem_locIntBallSubgroup, AddSubgroup.coe_add, AddSubgroup.coe_neg] at h1
    rw [show q_r.out.1 - r₀ = -(-q_r.out.1 + r_el.1) by simp [r_el]; ring, Valuation.map_neg]
    exact h1
  have hm12_exp : (WithZero.exp (-(m₂ : ℤ)) : WithZero (Multiplicative ℤ)) ≤ WithZero.exp (-(m₁ : ℤ)) :=
    WithZero.exp_le_exp.mpr (by omega)
  let e_sub : S_sub ≃ S_zero :=
    { toFun := fun x ↦ ⟨x.1 - q_r, by
        have hd : Valued.v (x.1.out.1 - ((x.1 - q_r).out.1 + q_r.out.1)) ≤ WithZero.exp (-(m₂ : ℤ)) := by
          have h := hshift_diff (x.1 - q_r) q_r
          rwa [sub_add_cancel] at h
        rw [show (x.1 - q_r).out.1 = (x.1.out.1 - r₀) - (q_r.out.1 - r₀) +
            ((x.1 - q_r).out.1 + q_r.out.1 - x.1.out.1) by ring]
        refine (Valuation.map_add _ _ _).trans (max_le
          ((Valuation.map_sub _ _ _).trans (max_le x.2 (hqr_diff.trans hm12_exp))) ?_)
        rw [show (x.1 - q_r).out.1 + q_r.out.1 - x.1.out.1 =
            -(x.1.out.1 - ((x.1 - q_r).out.1 + q_r.out.1)) by ring, Valuation.map_neg]
        exact hd.trans hm12_exp⟩
      invFun := fun y ↦ ⟨y.1 + q_r, by
        rw [show (y.1 + q_r).out.1 - r₀ = y.1.out.1 + (q_r.out.1 - r₀) +
            ((y.1 + q_r).out.1 - (y.1.out.1 + q_r.out.1)) by ring]
        exact (Valuation.map_add _ _ _).trans (max_le
          ((Valuation.map_add _ _ _).trans (max_le y.2 (hqr_diff.trans hm12_exp)))
          ((hshift_diff y.1 q_r).trans hm12_exp))⟩
      left_inv := fun x ↦ Subtype.ext (sub_add_cancel x.1 q_r)
      right_inv := fun y ↦ Subtype.ext (add_sub_cancel_right y.1 q_r) }
  let e_add : S_add ≃ S_zero :=
    { toFun := fun x ↦ ⟨x.1 + q_r, by
        rw [show (x.1 + q_r).out.1 = (x.1.out.1 + r₀) + (q_r.out.1 - r₀) +
            ((x.1 + q_r).out.1 - (x.1.out.1 + q_r.out.1)) by ring]
        exact (Valuation.map_add _ _ _).trans (max_le
          ((Valuation.map_add _ _ _).trans (max_le x.2 (hqr_diff.trans hm12_exp)))
          ((hshift_diff x.1 q_r).trans hm12_exp))⟩
      invFun := fun y ↦ ⟨y.1 - q_r, by
        have hd : Valued.v (y.1.out.1 - ((y.1 - q_r).out.1 + q_r.out.1)) ≤ WithZero.exp (-(m₂ : ℤ)) := by
          have h := hshift_diff (y.1 - q_r) q_r
          rwa [sub_add_cancel] at h
        rw [show (y.1 - q_r).out.1 + r₀ = y.1.out.1 - (q_r.out.1 - r₀) +
            ((y.1 - q_r).out.1 + q_r.out.1 - y.1.out.1) by ring]
        refine (Valuation.map_add _ _ _).trans (max_le
          ((Valuation.map_sub _ _ _).trans (max_le y.2 (hqr_diff.trans hm12_exp))) ?_)
        rw [show (y.1 - q_r).out.1 + q_r.out.1 - y.1.out.1 =
            -(y.1.out.1 - ((y.1 - q_r).out.1 + q_r.out.1)) by ring, Valuation.map_neg]
        exact hd.trans hm12_exp⟩
      left_inv := fun x ↦ Subtype.ext (add_sub_cancel_right x.1 q_r)
      right_inv := fun y ↦ Subtype.ext (sub_add_cancel y.1 q_r) }
  have hfin_z : Finite S_zero :=
    let _ : Finite (B₀ ⧸ Bm₂) := finite_locIntBall_quot v m₂
    inferInstance
  have hfin_sub : Finite S_sub := Finite.of_equiv S_zero e_sub.symm
  have hfin_add : Finite S_add := Finite.of_equiv S_zero e_add.symm
  rw [Nat.card_congr e_sum, Nat.card_sum, Nat.card_congr e_sub, Nat.card_congr e_add,
    card_ball_quot_filter v hm12, two_mul]

end BaseCaseMatching

end Lib.HilbertGalois.QBCR
