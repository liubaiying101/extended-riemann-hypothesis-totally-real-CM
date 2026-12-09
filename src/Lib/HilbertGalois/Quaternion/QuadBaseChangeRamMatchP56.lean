module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP32
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP45
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP47
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP55
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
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

lemma wBallQuot_card_pair {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    {π : (New.LocField w)ˣ} (hπv : Valued.v (π : New.LocField w) = WithZero.exp (-1))
    (hπσ : New.locMap (quadExtGalAut F d).toRingHom hwσ (π : New.LocField w) = -(π : New.LocField w))
    (ℓ : ℕ) (P_w : New.LocField w → Prop) (P_v : New.LocField (w.below F) → New.LocField (w.below F) → Prop)
    (hP_cong : ∀ z₁ z₂ : New.LocField w, Valued.v z₁ ≤ 1 → Valued.v z₂ ≤ 1 →
      Valued.v (z₁ - z₂) ≤ WithZero.exp (-(ℓ : ℤ)) → (P_w z₁ ↔ P_w z₂))
    (hP_iff : ∀ a b : New.LocField (w.below F), Valued.v a ≤ 1 → Valued.v b ≤ 1 →
      (P_w (New.locMap (algebraMap F (quadExtField F d)) rfl a +
        New.locMap (algebraMap F (quadExtField F d)) rfl b * (π : New.LocField w)) ↔ P_v a b)) :
    let v := w.below F
    let B₀_w := locIntBallSubgroup w 0
    let B₀_v := locIntBallSubgroup v 0
    let Bℓ_w := (locIntBallSubgroup w (ℓ : ℤ)).addSubgroupOf B₀_w
    let BM_v := (locIntBallSubgroup v (((ℓ + 1) / 2 : ℕ) : ℤ)).addSubgroupOf B₀_v
    let BN_v := (locIntBallSubgroup v ((ℓ / 2 : ℕ) : ℤ)).addSubgroupOf B₀_v
    Nat.card {z : B₀_w ⧸ Bℓ_w // P_w z.out.1} =
      Nat.card {p : (B₀_v ⧸ BM_v) × (B₀_v ⧸ BN_v) // P_v p.1.out.1 p.2.out.1} := by
  intro v B₀_w B₀_v Bℓ_w BM_v BN_v
  let ι : New.LocField v →+* New.LocField w := New.locMap (algebraMap F (quadExtField F d)) rfl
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
  let decomp (x : New.LocField w) : New.LocField v × New.LocField v :=
    (locMap_basis_decomp hd hd8 hσ w hwσ hram hπv hπσ x).choose
  have hdecomp (x : New.LocField w) : x = ι (decomp x).1 + ι (decomp x).2 * (π : New.LocField w) :=
    (locMap_basis_decomp hd hd8 hσ w hwσ hram hπv hπσ x).choose_spec.1
  have hle0 (a b : New.LocField v) :
      Valued.v (ι a + ι b * (π : New.LocField w)) ≤ 1 ↔ Valued.v a ≤ 1 ∧ Valued.v b ≤ 1 := by
    simpa using hle_iff a b 0
  have hdecomp_add (x y : New.LocField w) : decomp (x + y) = decomp x + decomp y := by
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
  let e_add := (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj).symm.trans
    (QuotientAddGroup.quotientAddEquivOfEq hker)
  have he_iff (z : B₀_w ⧸ Bℓ_w) :
      P_w z.out.1 ↔ P_v (e_add.symm z).1.out.1 (e_add.symm z).2.out.1 := by
    let p := e_add.symm z
    have hz_mk : z = QuotientAddGroup.mk z.out := (Quotient.out_eq' z).symm
    have hp_mk : p = φ z.out := by
      dsimp only [p, e_add]
      conv_lhs => rw [hz_mk]
      change (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)
        ((QuotientAddGroup.quotientAddEquivOfEq hker).symm (QuotientAddGroup.mk z.out)) = φ z.out
      rfl
    have hqa : (φ z.out).1 = p.1 := congrArg Prod.fst hp_mk.symm
    have hqb : (φ z.out).2 = p.2 := congrArg Prod.snd hp_mk.symm
    have hdiff_a : Valued.v ((decomp z.out.1).1 - p.1.out.1) ≤
        WithZero.exp (-(((ℓ + 1) / 2 : ℕ) : ℤ)) := by
      have h0 := (hle0 (decomp z.out.1).1 (decomp z.out.1).2).mp (by
        rw [← hdecomp z.out.1]; exact (mem_locIntBallSubgroup_zero w).mp z.out.2)
      have hmk : QuotientAddGroup.mk (⟨(decomp z.out.1).1, (mem_locIntBallSubgroup_zero v).mpr h0.1⟩ : B₀_v) =
          QuotientAddGroup.mk p.1.out := hqa.trans (Quotient.out_eq' p.1).symm
      have hmem := QuotientAddGroup.eq.mp hmk.symm
      rw [AddSubgroup.mem_addSubgroupOf, mem_locIntBallSubgroup, AddSubgroup.coe_add, AddSubgroup.coe_neg] at hmem
      rw [show (decomp z.out.1).1 - p.1.out.1 = -p.1.out.1 + (decomp z.out.1).1 by ring]
      exact hmem
    have hdiff_b : Valued.v ((decomp z.out.1).2 - p.2.out.1) ≤
        WithZero.exp (-((ℓ / 2 : ℕ) : ℤ)) := by
      have h0 := (hle0 (decomp z.out.1).1 (decomp z.out.1).2).mp (by
        rw [← hdecomp z.out.1]; exact (mem_locIntBallSubgroup_zero w).mp z.out.2)
      have hmk : QuotientAddGroup.mk (⟨(decomp z.out.1).2, (mem_locIntBallSubgroup_zero v).mpr h0.2⟩ : B₀_v) =
          QuotientAddGroup.mk p.2.out := hqb.trans (Quotient.out_eq' p.2).symm
      have hmem := QuotientAddGroup.eq.mp hmk.symm
      rw [AddSubgroup.mem_addSubgroupOf, mem_locIntBallSubgroup, AddSubgroup.coe_add, AddSubgroup.coe_neg] at hmem
      rw [show (decomp z.out.1).2 - p.2.out.1 = -p.2.out.1 + (decomp z.out.1).2 by ring]
      exact hmem
    have hdiff_w : Valued.v (z.out.1 - (ι p.1.out.1 + ι p.2.out.1 * (π : New.LocField w))) ≤
        WithZero.exp (-(ℓ : ℤ)) := by
      have hsub : z.out.1 - (ι p.1.out.1 + ι p.2.out.1 * (π : New.LocField w)) =
          ι ((decomp z.out.1).1 - p.1.out.1) + ι ((decomp z.out.1).2 - p.2.out.1) * (π : New.LocField w) := by
        conv_lhs => rw [hdecomp z.out.1]
        simp only [map_sub]; ring
      rw [hsub, hle_iff]
      exact ⟨hdiff_a, hdiff_b⟩
    have hp1_le : Valued.v p.1.out.1 ≤ 1 := (mem_locIntBallSubgroup_zero v).mp p.1.out.2
    have hp2_le : Valued.v p.2.out.1 ≤ 1 := (mem_locIntBallSubgroup_zero v).mp p.2.out.2
    have hw_le : Valued.v (ι p.1.out.1 + ι p.2.out.1 * (π : New.LocField w)) ≤ 1 :=
      (hle0 p.1.out.1 p.2.out.1).mpr ⟨hp1_le, hp2_le⟩
    rw [hP_cong z.out.1 _ ((mem_locIntBallSubgroup_zero w).mp z.out.2) hw_le hdiff_w]
    exact hP_iff p.1.out.1 p.2.out.1 hp1_le hp2_le
  exact Nat.card_congr (Equiv.subtypeEquiv e_add.symm he_iff)

lemma wBallQuot_box_card {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    {π : (New.LocField w)ˣ} (hπv : Valued.v (π : New.LocField w) = WithZero.exp (-1))
    (hπσ : New.locMap (quadExtGalAut F d).toRingHom hwσ (π : New.LocField w) = -(π : New.LocField w))
    {ℓ m₁ m₂ : ℕ} (hm1 : m₁ ≤ (ℓ + 1) / 2) (hm2 : m₂ ≤ ℓ / 2)
    (P_w : New.LocField w → Prop)
    (hP_cong : ∀ z₁ z₂ : New.LocField w, Valued.v z₁ ≤ 1 → Valued.v z₂ ≤ 1 →
      Valued.v (z₁ - z₂) ≤ WithZero.exp (-(ℓ : ℤ)) → (P_w z₁ ↔ P_w z₂))
    (hP_iff : ∀ a b : New.LocField (w.below F), Valued.v a ≤ 1 → Valued.v b ≤ 1 →
      (P_w (New.locMap (algebraMap F (quadExtField F d)) rfl a +
        New.locMap (algebraMap F (quadExtField F d)) rfl b * (π : New.LocField w)) ↔
        Valued.v a ≤ WithZero.exp (-(m₁ : ℤ)) ∧ Valued.v b ≤ WithZero.exp (-(m₂ : ℤ)))) :
    let v := w.below F
    let B₀_w := locIntBallSubgroup w 0
    let Bℓ_w := (locIntBallSubgroup w (ℓ : ℤ)).addSubgroupOf B₀_w
    Nat.card {z : B₀_w ⧸ Bℓ_w // P_w z.out.1} = v.q ^ (ℓ - (m₁ + m₂)) := by
  intro v B₀_w Bℓ_w
  let B₀_v := locIntBallSubgroup v 0
  let BM_v := (locIntBallSubgroup v (((ℓ + 1) / 2 : ℕ) : ℤ)).addSubgroupOf B₀_v
  let BN_v := (locIntBallSubgroup v ((ℓ / 2 : ℕ) : ℤ)).addSubgroupOf B₀_v
  rw [wBallQuot_card_pair hd hd8 hσ w hwσ hram hπv hπσ ℓ P_w
    (fun a b ↦ Valued.v a ≤ WithZero.exp (-(m₁ : ℤ)) ∧ Valued.v b ≤ WithZero.exp (-(m₂ : ℤ)))
    hP_cong hP_iff]
  let e_prod : {p : (B₀_v ⧸ BM_v) × (B₀_v ⧸ BN_v) //
      Valued.v p.1.out.1 ≤ WithZero.exp (-(m₁ : ℤ)) ∧
      Valued.v p.2.out.1 ≤ WithZero.exp (-(m₂ : ℤ))} ≃
      {a : B₀_v ⧸ BM_v // Valued.v a.out.1 ≤ WithZero.exp (-(m₁ : ℤ))} ×
      {b : B₀_v ⧸ BN_v // Valued.v b.out.1 ≤ WithZero.exp (-(m₂ : ℤ))} :=
    { toFun := fun p ↦ (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
      invFun := fun q ↦ ⟨(q.1.1, q.2.1), q.1.2, q.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e_prod, Nat.card_prod, card_ball_quot_filter v hm1,
    card_ball_quot_filter v hm2, ← pow_add]
  congr 1; omega

lemma card_ball_quot_mul_sq_lift {d : ℕ} (_hd : 0 < d) (hd8 : d % 8 = 1)
    (_hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (_hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (ϖ : (New.LocField (w.below F))ˣ) (hϖv : Valued.v (ϖ : New.LocField (w.below F)) = WithZero.exp (-1))
    {s m₁ m₂ : ℕ} (hs : s ≤ m₂) (hm1 : 1 ≤ m₁) (hm12 : m₁ ≤ m₂ - s)
    {c : New.LocField (w.below F)} (hc1 : Valued.v c = 1)
    (hc_sq : IsSquare (IsLocalRing.residue (New.LocInt (w.below F)) ⟨c, hc1.le⟩)) :
    let v := w.below F
    let B₀ := locIntBallSubgroup v 0
    let Bm₂ := (locIntBallSubgroup v (m₂ : ℤ)).addSubgroupOf B₀
    Nat.card {x : B₀ ⧸ Bm₂ // Valued.v x.out.1 ≤ WithZero.exp (-(s : ℤ)) ∧
        Valued.v (((ϖ : New.LocField v) ^ (-(s : ℤ)) * x.out.1) ^ 2 - c) ≤ WithZero.exp (-(m₁ : ℤ))} =
      2 * v.q ^ ((m₂ - s) - m₁) := by
  intro v B₀ Bm₂
  let Bm₂' := (locIntBallSubgroup v ((m₂ - s : ℕ) : ℤ)).addSubgroupOf B₀
  let S_src := {x : B₀ ⧸ Bm₂ // Valued.v x.out.1 ≤ WithZero.exp (-(s : ℤ)) ∧
      Valued.v (((ϖ : New.LocField v) ^ (-(s : ℤ)) * x.out.1) ^ 2 - c) ≤ WithZero.exp (-(m₁ : ℤ))}
  let S_dst := {y : B₀ ⧸ Bm₂' // Valued.v (y.out.1 ^ 2 - c) ≤ WithZero.exp (-(m₁ : ℤ))}
  have h2v : Valued.v (2 : New.LocField v) = 1 := v_two_eq_one_of_ram hd8 w hram
  have hmul_le_1 {t : New.LocField v} (ht : Valued.v t ≤ WithZero.exp (-(s : ℤ))) :
      Valued.v ((ϖ : New.LocField v) ^ (-(s : ℤ)) * t) ≤ 1 := by
    rw [map_mul, map_zpow₀, hϖv, ← WithZero.exp_zsmul, show (-(s : ℤ)) • (-1 : ℤ) = (s : ℤ) by simp]
    calc WithZero.exp (s : ℤ) * Valued.v t ≤ WithZero.exp (s : ℤ) * WithZero.exp (-(s : ℤ)) :=
          mul_le_mul_of_nonneg_left ht WithZero.exp_pos.le
      _ = 1 := by rw [← WithZero.exp_add]; simp
  have hmul_s_le {t : New.LocField v} (ht : Valued.v t ≤ 1) :
      Valued.v ((ϖ : New.LocField v) ^ (s : ℤ) * t) ≤ WithZero.exp (-(s : ℤ)) := by
    rw [map_mul, map_zpow₀, hϖv, ← WithZero.exp_zsmul, show (s : ℤ) • (-1 : ℤ) = -(s : ℤ) by simp]
    calc WithZero.exp (-(s : ℤ)) * Valued.v t ≤ WithZero.exp (-(s : ℤ)) * 1 :=
          mul_le_mul_of_nonneg_left ht WithZero.exp_pos.le
      _ = WithZero.exp (-(s : ℤ)) := mul_one _
  have hmul_s_1 {t : New.LocField v} (ht : Valued.v t ≤ 1) :
      Valued.v ((ϖ : New.LocField v) ^ (s : ℤ) * t) ≤ 1 :=
    (hmul_s_le ht).trans (WithZero.exp_le_one_iff.mpr (by omega))
  have hq_diff_m₂ (x : B₀ ⧸ Bm₂) (t : B₀) (hmk : QuotientAddGroup.mk t = x) :
      Valued.v (x.out.1 - t.1) ≤ WithZero.exp (-(m₂ : ℤ)) := by
    have hrel := QuotientAddGroup.eq.mp ((Quotient.out_eq' x).trans hmk.symm)
    rw [AddSubgroup.mem_addSubgroupOf, mem_locIntBallSubgroup, AddSubgroup.coe_add, AddSubgroup.coe_neg] at hrel
    rw [show x.out.1 - t.1 = -(-x.out.1 + t.1) by ring, Valuation.map_neg]
    exact hrel
  have hq_diff_m₂' (y : B₀ ⧸ Bm₂') (t : B₀) (hmk : QuotientAddGroup.mk t = y) :
      Valued.v (y.out.1 - t.1) ≤ WithZero.exp (-((m₂ - s : ℕ) : ℤ)) := by
    have hrel := QuotientAddGroup.eq.mp ((Quotient.out_eq' y).trans hmk.symm)
    rw [AddSubgroup.mem_addSubgroupOf, mem_locIntBallSubgroup, AddSubgroup.coe_add, AddSubgroup.coe_neg] at hrel
    rw [show y.out.1 - t.1 = -(-y.out.1 + t.1) by ring, Valuation.map_neg]
    exact hrel
  have hsq_diff_cong {a b : New.LocField v} (ha : Valued.v a ≤ 1) (hb : Valued.v b ≤ 1)
      (hab : Valued.v (a - b) ≤ WithZero.exp (-(m₁ : ℤ))) :
      Valued.v (a ^ 2 - c) ≤ WithZero.exp (-(m₁ : ℤ)) ↔
        Valued.v (b ^ 2 - c) ≤ WithZero.exp (-(m₁ : ℤ)) := by
    have hsq_ab : Valued.v (a ^ 2 - b ^ 2) ≤ WithZero.exp (-(m₁ : ℤ)) := by
      rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, map_mul]
      calc Valued.v (a - b) * Valued.v (a + b) ≤ WithZero.exp (-(m₁ : ℤ)) * 1 :=
            mul_le_mul' hab ((Valuation.map_add _ _ _).trans (max_le ha hb))
        _ = WithZero.exp (-(m₁ : ℤ)) := mul_one _
    constructor <;> intro h
    · rw [show b ^ 2 - c = (a ^ 2 - c) - (a ^ 2 - b ^ 2) by ring, sub_eq_add_neg]
      exact (Valuation.map_add _ _ _).trans (max_le h (by rw [Valuation.map_neg]; exact hsq_ab))
    · rw [show a ^ 2 - c = (b ^ 2 - c) + (a ^ 2 - b ^ 2) by ring]
      exact (Valuation.map_add _ _ _).trans (max_le h hsq_ab)
  let toF (x : S_src) : B₀ ⧸ Bm₂' :=
    QuotientAddGroup.mk ⟨(ϖ : New.LocField v) ^ (-(s : ℤ)) * x.1.out.1,
      (mem_locIntBallSubgroup_zero v).mpr (hmul_le_1 x.2.1)⟩
  let invF (y : S_dst) : B₀ ⧸ Bm₂ :=
    QuotientAddGroup.mk ⟨(ϖ : New.LocField v) ^ (s : ℤ) * y.1.out.1,
      (mem_locIntBallSubgroup_zero v).mpr (hmul_s_1 ((mem_locIntBallSubgroup_zero v).mp y.1.out.2))⟩
  have htoF_mem (x : S_src) : Valued.v ((toF x).out.1 ^ 2 - c) ≤ WithZero.exp (-(m₁ : ℤ)) := by
    have hd := hq_diff_m₂' (toF x) _ rfl
    refine (hsq_diff_cong ((mem_locIntBallSubgroup_zero v).mp (toF x).out.2) (hmul_le_1 x.2.1) ?_).mpr x.2.2
    exact hd.trans (WithZero.exp_le_exp.mpr (by omega))
  have hinvF_mem (y : S_dst) : Valued.v (invF y).out.1 ≤ WithZero.exp (-(s : ℤ)) ∧
      Valued.v (((ϖ : New.LocField v) ^ (-(s : ℤ)) * (invF y).out.1) ^ 2 - c) ≤ WithZero.exp (-(m₁ : ℤ)) := by
    have hd := hq_diff_m₂ (invF y) _ rfl
    have hval1 : Valued.v (invF y).out.1 ≤ WithZero.exp (-(s : ℤ)) := by
      rw [show (invF y).out.1 = ((invF y).out.1 - (ϖ : New.LocField v) ^ (s : ℤ) * y.1.out.1) +
          (ϖ : New.LocField v) ^ (s : ℤ) * y.1.out.1 by ring]
      exact (Valuation.map_add _ _ _).trans (max_le
        (hd.trans (WithZero.exp_le_exp.mpr (by omega)))
        (hmul_s_le ((mem_locIntBallSubgroup_zero v).mp y.1.out.2)))
    have hdiff_y : Valued.v ((ϖ : New.LocField v) ^ (-(s : ℤ)) * (invF y).out.1 - y.1.out.1) ≤
        WithZero.exp (-(m₁ : ℤ)) := by
      have heq : (ϖ : New.LocField v) ^ (-(s : ℤ)) * (invF y).out.1 - y.1.out.1 =
          (ϖ : New.LocField v) ^ (-(s : ℤ)) * ((invF y).out.1 - (ϖ : New.LocField v) ^ (s : ℤ) * y.1.out.1) := by
        rw [mul_sub, ← mul_assoc, ← zpow_add₀ ϖ.ne_zero, neg_add_cancel, zpow_zero, one_mul]
      rw [heq, map_mul, map_zpow₀, hϖv, ← WithZero.exp_zsmul, show (-(s : ℤ)) • (-1 : ℤ) = (s : ℤ) by simp]
      calc WithZero.exp (s : ℤ) * Valued.v ((invF y).out.1 - (ϖ : New.LocField v) ^ (s : ℤ) * y.1.out.1)
          ≤ WithZero.exp (s : ℤ) * WithZero.exp (-(m₂ : ℤ)) := mul_le_mul_of_nonneg_left hd WithZero.exp_pos.le
        _ = WithZero.exp ((s : ℤ) + -(m₂ : ℤ)) := (WithZero.exp_add _ _).symm
        _ ≤ WithZero.exp (-(m₁ : ℤ)) := WithZero.exp_le_exp.mpr (by omega)
    exact ⟨hval1, (hsq_diff_cong (hmul_le_1 hval1) ((mem_locIntBallSubgroup_zero v).mp y.1.out.2) hdiff_y).mpr y.2⟩
  let e_lift : S_src ≃ S_dst :=
    { toFun := fun x ↦ ⟨toF x, htoF_mem x⟩
      invFun := fun y ↦ ⟨invF y, hinvF_mem y⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        change invF ⟨toF x, htoF_mem x⟩ = x.1
        dsimp only [invF]
        conv_rhs => rw [← Quotient.out_eq' x.1]
        refine QuotientAddGroup.eq.mpr ?_
        rw [AddSubgroup.mem_addSubgroupOf, mem_locIntBallSubgroup, AddSubgroup.coe_add, AddSubgroup.coe_neg]
        change Valued.v (-((ϖ : New.LocField v) ^ (s : ℤ) * (toF x).out.1) + x.1.out.1) ≤
          WithZero.exp (-(m₂ : ℤ))
        have hd := hq_diff_m₂' (toF x) _ rfl
        have heq : -((ϖ : New.LocField v) ^ (s : ℤ) * (toF x).out.1) + x.1.out.1 =
            -((ϖ : New.LocField v) ^ (s : ℤ) * ((toF x).out.1 - (ϖ : New.LocField v) ^ (-(s : ℤ)) * x.1.out.1)) := by
          rw [mul_sub, ← mul_assoc, ← zpow_add₀ ϖ.ne_zero, add_neg_cancel, zpow_zero, one_mul]; ring
        rw [heq, Valuation.map_neg, map_mul, map_zpow₀, hϖv, ← WithZero.exp_zsmul,
          show (s : ℤ) • (-1 : ℤ) = -(s : ℤ) by simp]
        calc WithZero.exp (-(s : ℤ)) * Valued.v ((toF x).out.1 - (ϖ : New.LocField v) ^ (-(s : ℤ)) * x.1.out.1)
            ≤ WithZero.exp (-(s : ℤ)) * WithZero.exp (-((m₂ - s : ℕ) : ℤ)) :=
              mul_le_mul_of_nonneg_left hd WithZero.exp_pos.le
          _ = WithZero.exp (-(m₂ : ℤ)) := by rw [← WithZero.exp_add]; congr 1; omega
      right_inv := fun y ↦ by
        apply Subtype.ext
        change toF ⟨invF y, hinvF_mem y⟩ = y.1
        dsimp only [toF]
        conv_rhs => rw [← Quotient.out_eq' y.1]
        refine QuotientAddGroup.eq.mpr ?_
        rw [AddSubgroup.mem_addSubgroupOf, mem_locIntBallSubgroup, AddSubgroup.coe_add, AddSubgroup.coe_neg]
        change Valued.v (-((ϖ : New.LocField v) ^ (-(s : ℤ)) * (invF y).out.1) + y.1.out.1) ≤
          WithZero.exp (-((m₂ - s : ℕ) : ℤ))
        have hd := hq_diff_m₂ (invF y) _ rfl
        have heq : -((ϖ : New.LocField v) ^ (-(s : ℤ)) * (invF y).out.1) + y.1.out.1 =
            -((ϖ : New.LocField v) ^ (-(s : ℤ)) * ((invF y).out.1 - (ϖ : New.LocField v) ^ (s : ℤ) * y.1.out.1)) := by
          rw [mul_sub, ← mul_assoc, ← zpow_add₀ ϖ.ne_zero, neg_add_cancel, zpow_zero, one_mul]; ring
        rw [heq, Valuation.map_neg, map_mul, map_zpow₀, hϖv, ← WithZero.exp_zsmul,
          show (-(s : ℤ)) • (-1 : ℤ) = (s : ℤ) by simp]
        calc WithZero.exp (s : ℤ) * Valued.v ((invF y).out.1 - (ϖ : New.LocField v) ^ (s : ℤ) * y.1.out.1)
            ≤ WithZero.exp (s : ℤ) * WithZero.exp (-(m₂ : ℤ)) :=
              mul_le_mul_of_nonneg_left hd WithZero.exp_pos.le
          _ = WithZero.exp (-((m₂ - s : ℕ) : ℤ)) := by rw [← WithZero.exp_add]; congr 1; omega }
  have _ : Finite (B₀ ⧸ Bm₂') := finite_locIntBall_quot v (m₂ - s)
  have _ : Finite S_dst := inferInstance
  rw [Nat.card_congr e_lift]
  exact card_sq_lift_mod _hd hd8 _hσ w _hwσ hram hm1 hm12 hc1 hc_sq

end BaseCaseMatching

end Lib.HilbertGalois.QBCR
