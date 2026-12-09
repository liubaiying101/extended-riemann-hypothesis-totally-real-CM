module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP32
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

section BaseCaseMatching
open scoped Pointwise
variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

lemma card_locIntBall_quot {K : Type} [Field K] [NumberField K]
    (u : New.FinPlace K) (m : ℕ) :
    Nat.card (locIntBallSubgroup u 0 ⧸
      (locIntBallSubgroup u m).addSubgroupOf (locIntBallSubgroup u 0)) = u.q ^ m := by
  let _ : Fintype (New.ResField u) := Fintype.ofFinite (New.ResField u)
  let ϖ : (New.LocField u)ˣ := New.uniformizer u
  induction m with
  | zero =>
    have hsub : (locIntBallSubgroup u (0 : ℕ)).addSubgroupOf (locIntBallSubgroup u 0) = ⊤ :=
      eq_top_iff.mpr fun x _ ↦ x.2
    have hsubsing : Subsingleton (↥(locIntBallSubgroup u 0) ⧸ (⊤ : AddSubgroup _)) :=
      ⟨Quotient.ind₂ fun x y ↦ QuotientAddGroup.eq.mpr trivial⟩
    rw [hsub, pow_zero, Nat.card_unique]
  | succ m ih =>
    let A := locIntBallSubgroup u 0
    let B := (locIntBallSubgroup u (m + 1 : ℕ)).addSubgroupOf A
    let C := (locIntBallSubgroup u (m : ℕ)).addSubgroupOf A
    have hx_le (x : A) : Valued.v x.1 ≤ 1 := by
      have h : Valued.v x.1 ≤ WithZero.exp (-(0 : ℤ)) := x.2
      simpa only [neg_zero, WithZero.exp_zero] using h
    let f : A → New.ResField u × (A ⧸ C) := fun x ↦
      let c : New.ResField u := IsLocalRing.residue (New.LocInt u) ⟨x.1, hx_le x⟩
      have hsub_lt : Valued.v (x.1 - (repRes u c : New.LocInt u)) < 1 := by
        change Valued.v (((⟨x.1, hx_le x⟩ : New.LocInt u) : New.LocField u) -
          (repRes u c : New.LocInt u)) < 1
        rw [v_sub_lt_one_iff_residue_eq u, residue_repRes u c]
      have hsub_le := val_le_exp_neg_one_of_lt_one u hsub_lt
      have hdiv_mem : Valued.v ((ϖ : New.LocField u)⁻¹ * (x.1 - (repRes u c : New.LocInt u))) ≤ 1 := by
        rw [map_mul, map_inv₀, New.v_uniformizer u]
        calc (WithZero.exp (-1))⁻¹ * Valued.v _ ≤ (WithZero.exp (-1))⁻¹ * WithZero.exp (-1) :=
              mul_le_mul_of_nonneg_left hsub_le zero_le
          _ = 1 := inv_mul_cancel₀ WithZero.exp_ne_zero
      (c, QuotientAddGroup.mk ⟨_, (mem_locIntBallSubgroup_zero u).mpr hdiv_mem⟩)
    have hf_inv (x y : A) : f x = f y ↔ -x + y ∈ B := by
      dsimp only [f]
      rw [Prod.ext_iff]
      let cx : New.ResField u := IsLocalRing.residue (New.LocInt u) ⟨x.1, hx_le x⟩
      let cy : New.ResField u := IsLocalRing.residue (New.LocInt u) ⟨y.1, hx_le y⟩
      have hc_iff : cx = cy ↔ Valued.v (y.1 - x.1) < 1 := by
        change IsLocalRing.residue (New.LocInt u) ⟨x.1, hx_le x⟩ =
          IsLocalRing.residue (New.LocInt u) ⟨y.1, hx_le y⟩ ↔ _
        rw [eq_comm, ← v_sub_lt_one_iff_residue_eq u]
      constructor
      · rintro ⟨hc, hq⟩
        have hq' := QuotientAddGroup.eq.mp hq
        rw [AddSubgroup.mem_addSubgroupOf, mem_locIntBallSubgroup] at hq'
        have hq'' : Valued.v (-((ϖ : New.LocField u)⁻¹ * (x.1 - (repRes u cx : New.LocInt u))) +
            (ϖ : New.LocField u)⁻¹ * (y.1 - (repRes u cy : New.LocInt u))) ≤ WithZero.exp (-(m : ℤ)) :=
          hq'
        dsimp only at hc
        change cx = cy at hc
        have hrep : (repRes u cx : New.LocInt u) = (repRes u cy : New.LocInt u) := by rw [hc]
        have heq_in : -(ϖ : New.LocField u)⁻¹ * (x.1 - (repRes u cx : New.LocInt u)) +
            (ϖ : New.LocField u)⁻¹ * (y.1 - (repRes u cy : New.LocInt u)) =
            (ϖ : New.LocField u)⁻¹ * (-x.1 + y.1) := by
          rw [hrep]; ring
        rw [show -(ϖ : New.LocField u)⁻¹ * (x.1 - (repRes u cx : New.LocInt u)) +
            (ϖ : New.LocField u)⁻¹ * (y.1 - (repRes u cy : New.LocInt u)) =
            -((ϖ : New.LocField u)⁻¹ * (x.1 - (repRes u cx : New.LocInt u))) +
              (ϖ : New.LocField u)⁻¹ * (y.1 - (repRes u cy : New.LocInt u)) by ring] at heq_in
        rw [heq_in, map_mul, map_inv₀, New.v_uniformizer u] at hq''
        rw [AddSubgroup.mem_addSubgroupOf, mem_locIntBallSubgroup]
        change Valued.v (-x.1 + y.1) ≤ WithZero.exp (-((m + 1 : ℕ) : ℤ))
        calc Valued.v (-x.1 + y.1) = WithZero.exp (-1) * ((WithZero.exp (-1))⁻¹ * Valued.v (-x.1 + y.1)) := by
              rw [← mul_assoc, mul_inv_cancel₀ WithZero.exp_ne_zero, one_mul]
          _ ≤ WithZero.exp (-1) * WithZero.exp (-(m : ℤ)) := mul_le_mul_of_nonneg_left hq'' zero_le
          _ = WithZero.exp (-((m + 1 : ℕ) : ℤ)) := by rw [← WithZero.exp_add]; congr 1; omega
      · intro hB
        have hB' : Valued.v (y.1 - x.1) ≤ WithZero.exp (-((m + 1 : ℕ) : ℤ)) := by
          have hB0 : Valued.v (-x.1 + y.1) ≤ WithZero.exp (-((m + 1 : ℕ) : ℤ)) :=
            (AddSubgroup.mem_addSubgroupOf.trans (mem_locIntBallSubgroup u _)).mp hB
          rw [show y.1 - x.1 = -x.1 + y.1 by ring]
          exact hB0
        have hlt1 : Valued.v (y.1 - x.1) < 1 :=
          hB'.trans_lt (WithZero.exp_lt_one_iff.mpr (by omega))
        have hc : cx = cy := hc_iff.mpr hlt1
        refine ⟨hc, QuotientAddGroup.eq.mpr ?_⟩
        have hrep : (repRes u cx : New.LocInt u) = (repRes u cy : New.LocInt u) := by rw [hc]
        rw [AddSubgroup.mem_addSubgroupOf, mem_locIntBallSubgroup]
        change Valued.v (-((ϖ : New.LocField u)⁻¹ * (x.1 - (repRes u cx : New.LocInt u))) +
            (ϖ : New.LocField u)⁻¹ * (y.1 - (repRes u cy : New.LocInt u))) ≤ WithZero.exp (-(m : ℤ))
        have heq_in : -((ϖ : New.LocField u)⁻¹ * (x.1 - (repRes u cx : New.LocInt u))) +
            (ϖ : New.LocField u)⁻¹ * (y.1 - (repRes u cy : New.LocInt u)) =
            (ϖ : New.LocField u)⁻¹ * (y.1 - x.1) := by
          rw [hrep]; ring
        rw [heq_in, map_mul, map_inv₀, New.v_uniformizer u]
        calc (WithZero.exp (-1))⁻¹ * Valued.v (y.1 - x.1)
            ≤ (WithZero.exp (-1))⁻¹ * WithZero.exp (-((m + 1 : ℕ) : ℤ)) :=
              mul_le_mul_of_nonneg_left hB' zero_le
          _ = WithZero.exp (-(m : ℤ)) := by
              rw [← WithZero.exp_neg, ← WithZero.exp_add]; congr 1; omega
    let mk_elt (p : New.ResField u × (A ⧸ C)) : A :=
      ⟨(repRes u p.1 : New.LocInt u) + (ϖ : New.LocField u) * p.2.out.1, by
        change Valued.v _ ≤ WithZero.exp (-(0 : ℤ))
        rw [neg_zero, WithZero.exp_zero]
        refine (Valuation.map_add _ _ _).trans (max_le (repRes u p.1).2 ?_)
        rw [map_mul, New.v_uniformizer u]
        calc WithZero.exp (-1) * Valued.v p.2.out.1 ≤ 1 * 1 :=
              mul_le_mul' (WithZero.exp_le_one_iff.mpr (by omega)) (hx_le p.2.out)
          _ = 1 := one_mul 1⟩
    let e : (A ⧸ B) ≃ New.ResField u × (A ⧸ C) :=
      { toFun := Quotient.lift f fun a b h ↦ (hf_inv a b).mpr (QuotientAddGroup.leftRel_apply.mp h)
        invFun := fun p ↦ QuotientAddGroup.mk (mk_elt p)
        left_inv := Quotient.ind fun x ↦ QuotientAddGroup.eq.mpr ((hf_inv _ _).mp (by
          dsimp only [f]
          set p := f x
          have hc_eq : IsLocalRing.residue (New.LocInt u) ⟨(mk_elt p).1, hx_le (mk_elt p)⟩ = p.1 := by
            rw [← residue_repRes u p.1, ← v_sub_lt_one_iff_residue_eq u]
            have heq : ((mk_elt p).1 : New.LocField u) - (repRes u p.1 : New.LocInt u) =
                (ϖ : New.LocField u) * p.2.out.1 := by dsimp only [mk_elt]; ring
            change Valued.v _ < 1
            rw [heq, map_mul, New.v_uniformizer u]
            calc WithZero.exp (-1) * Valued.v p.2.out.1 ≤ WithZero.exp (-1) * 1 :=
                  mul_le_mul_of_nonneg_left (hx_le p.2.out) zero_le
              _ = WithZero.exp (-1) := mul_one _
              _ < 1 := WithZero.exp_lt_one_iff.mpr (by omega)
          refine Prod.ext hc_eq ?_
          have hrep : (repRes u (IsLocalRing.residue (New.LocInt u) ⟨(mk_elt p).1, hx_le (mk_elt p)⟩) :
              New.LocInt u) = (repRes u p.1 : New.LocInt u) := by rw [hc_eq]
          refine (QuotientAddGroup.eq.mpr ?_).trans (Quotient.out_eq' p.2)
          change Valued.v (-((ϖ : New.LocField u)⁻¹ * ((mk_elt p).1 -
              (repRes u (IsLocalRing.residue (New.LocInt u) ⟨(mk_elt p).1, hx_le (mk_elt p)⟩) :
                New.LocInt u))) + p.2.out.1) ≤ WithZero.exp (-(m : ℤ))
          rw [hrep]
          have heq : -((ϖ : New.LocField u)⁻¹ * ((mk_elt p).1 - (repRes u p.1 : New.LocInt u))) +
              p.2.out.1 = 0 := by
            dsimp only [mk_elt]
            field_simp [ϖ.ne_zero]; ring
          rw [heq, Valuation.map_zero]
          exact zero_le))
        right_inv := fun p ↦ by
          dsimp only [f]
          have hc : IsLocalRing.residue (New.LocInt u) ⟨(mk_elt p).1, hx_le (mk_elt p)⟩ = p.1 := by
            rw [← residue_repRes u p.1, ← v_sub_lt_one_iff_residue_eq u]
            have heq : ((mk_elt p).1 : New.LocField u) - (repRes u p.1 : New.LocInt u) =
                (ϖ : New.LocField u) * p.2.out.1 := by dsimp only [mk_elt]; ring
            change Valued.v _ < 1
            rw [heq, map_mul, New.v_uniformizer u]
            calc WithZero.exp (-1) * Valued.v p.2.out.1 ≤ WithZero.exp (-1) * 1 :=
                  mul_le_mul_of_nonneg_left (hx_le p.2.out) zero_le
              _ = WithZero.exp (-1) := mul_one _
              _ < 1 := WithZero.exp_lt_one_iff.mpr (by omega)
          refine Prod.ext hc ?_
          refine (QuotientAddGroup.eq.mpr ?_).trans (Quotient.out_eq' p.2)
          have hrep : (repRes u (IsLocalRing.residue (New.LocInt u) ⟨(mk_elt p).1, hx_le (mk_elt p)⟩) :
              New.LocInt u) = (repRes u p.1 : New.LocInt u) := by rw [hc]
          change Valued.v (-((ϖ : New.LocField u)⁻¹ * ((mk_elt p).1 -
              (repRes u (IsLocalRing.residue (New.LocInt u) ⟨(mk_elt p).1, hx_le (mk_elt p)⟩) :
                New.LocInt u))) + p.2.out.1) ≤ WithZero.exp (-(m : ℤ))
          rw [hrep]
          have heq : -((ϖ : New.LocField u)⁻¹ * ((mk_elt p).1 - (repRes u p.1 : New.LocInt u))) +
              p.2.out.1 = 0 := by
            dsimp only [mk_elt]
            field_simp [ϖ.ne_zero]; ring
          rw [heq, Valuation.map_zero]
          exact zero_le }
    rw [Nat.card_congr e, Nat.card_prod, New.card_ResField, ih, pow_succ']

lemma card_locIntBall_interval {K : Type} [Field K] [NumberField K]
    (u : New.FinPlace K) {a b : ℤ} (hab : a ≤ b) :
    Nat.card (locIntBallSubgroup u a ⧸
      (locIntBallSubgroup u b).addSubgroupOf (locIntBallSubgroup u a)) = u.q ^ (b - a).toNat := by
  let ϖ : (New.LocField u)ˣ := New.uniformizer u
  let m : ℕ := (b - a).toNat
  have hba : b = a + (m : ℤ) := by dsimp only [m]; omega
  let φ : locIntBallSubgroup u a ≃+ locIntBallSubgroup u 0 :=
    { toFun := fun x ↦ ⟨(ϖ : New.LocField u) ^ (-a) * x.1, (mem_locIntBallSubgroup_zero u).mpr (by
        have hx2 : Valued.v x.1 ≤ WithZero.exp (-a) := (mem_locIntBallSubgroup u a).mp x.2
        rw [map_mul, map_zpow₀, New.v_uniformizer u, ← WithZero.exp_zsmul]
        calc WithZero.exp ((-a) • (-1 : ℤ)) * Valued.v x.1
            ≤ WithZero.exp a * WithZero.exp (-a) := by
              rw [show (-a) • (-1 : ℤ) = a by simp]
              exact mul_le_mul_of_nonneg_left hx2 zero_le
          _ = 1 := by rw [← WithZero.exp_add]; simp)⟩
      invFun := fun y ↦ ⟨(ϖ : New.LocField u) ^ a * y.1, (mem_locIntBallSubgroup u a).mpr (by
        rw [map_mul, map_zpow₀, New.v_uniformizer u, ← WithZero.exp_zsmul]
        have hy0 : Valued.v y.1 ≤ 1 := (mem_locIntBallSubgroup_zero u).mp y.2
        calc WithZero.exp (a • (-1 : ℤ)) * Valued.v y.1
            ≤ WithZero.exp (-a) * 1 := by
              rw [show a • (-1 : ℤ) = -a by simp]
              exact mul_le_mul_of_nonneg_left hy0 zero_le
          _ = WithZero.exp (-a) := mul_one _)⟩
      left_inv := fun x ↦ Subtype.ext (by
        change (ϖ : New.LocField u) ^ a * ((ϖ : New.LocField u) ^ (-a) * x.1) = x.1
        rw [← mul_assoc, ← zpow_add₀ ϖ.ne_zero]; simp)
      right_inv := fun y ↦ Subtype.ext (by
        change (ϖ : New.LocField u) ^ (-a) * ((ϖ : New.LocField u) ^ a * y.1) = y.1
        rw [← mul_assoc, ← zpow_add₀ ϖ.ne_zero]; simp)
      map_add' := fun x₁ x₂ ↦ Subtype.ext (mul_add _ x₁.1 x₂.1) }
  have hmap : ((locIntBallSubgroup u b).addSubgroupOf (locIntBallSubgroup u a)).map φ.toAddMonoidHom =
      (locIntBallSubgroup u (m : ℕ)).addSubgroupOf (locIntBallSubgroup u 0) := by
    ext y
    simp only [AddSubgroup.mem_map, AddEquiv.toAddMonoidHom_eq_coe, AddSubgroup.mem_addSubgroupOf]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_locIntBallSubgroup] at hx ⊢
      change Valued.v ((ϖ : New.LocField u) ^ (-a) * x.1) ≤ WithZero.exp (-(m : ℤ))
      rw [map_mul, map_zpow₀, New.v_uniformizer u, ← WithZero.exp_zsmul,
        show (-a) • (-1 : ℤ) = a by simp]
      calc WithZero.exp a * Valued.v x.1 ≤ WithZero.exp a * WithZero.exp (-b) :=
            mul_le_mul_of_nonneg_left hx zero_le
        _ = WithZero.exp (-(m : ℤ)) := by rw [← WithZero.exp_add, hba]; congr 1; omega
    · intro hy
      rw [mem_locIntBallSubgroup] at hy
      refine ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
      rw [mem_locIntBallSubgroup]
      change Valued.v ((ϖ : New.LocField u) ^ a * y.1) ≤ WithZero.exp (-b)
      rw [map_mul, map_zpow₀, New.v_uniformizer u, ← WithZero.exp_zsmul,
        show a • (-1 : ℤ) = -a by simp]
      calc WithZero.exp (-a) * Valued.v y.1 ≤ WithZero.exp (-a) * WithZero.exp (-(m : ℤ)) :=
            mul_le_mul_of_nonneg_left hy zero_le
        _ = WithZero.exp (-b) := by rw [← WithZero.exp_add, hba]; congr 1; omega
  have he : (locIntBallSubgroup u a ⧸
      (locIntBallSubgroup u b).addSubgroupOf (locIntBallSubgroup u a)) ≃
      (locIntBallSubgroup u 0 ⧸
      (locIntBallSubgroup u (m : ℕ)).addSubgroupOf (locIntBallSubgroup u 0)) :=
    (addQuotientEquivOfAddEquiv φ _).toEquiv.trans
      (QuotientAddGroup.quotientAddEquivOfEq hmap).toEquiv
  rw [Nat.card_congr he, card_locIntBall_quot]

lemma card_locInt_quot_mul {K : Type} [Field K] [NumberField K]
    (u : New.FinPlace K) {d : New.LocInt u} {m : ℕ}
    (hd : Valued.v (d : New.LocField u) = WithZero.exp (-(m : ℤ))) :
    Nat.card (New.LocInt u ⧸ (AddMonoidHom.mulLeft d).range) = u.q ^ m := by
  have hd_ne : (d : New.LocField u) ≠ 0 :=
    Valued.v.zero_iff.not.mp (by rw [hd]; exact WithZero.exp_ne_zero)
  let eInt : New.LocInt u ≃+ locIntBallSubgroup u 0 :=
    { toFun := fun x ↦ ⟨x.1, (mem_locIntBallSubgroup_zero u).mpr x.2⟩
      invFun := fun y ↦ ⟨y.1, (mem_locIntBallSubgroup_zero u).mp y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have hmap : (AddMonoidHom.mulLeft d).range.map eInt.toAddMonoidHom =
      (locIntBallSubgroup u (m : ℕ)).addSubgroupOf (locIntBallSubgroup u 0) := by
    ext y
    simp only [AddSubgroup.mem_map, AddMonoidHom.mem_range, AddEquiv.toAddMonoidHom_eq_coe,
      AddSubgroup.mem_addSubgroupOf]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      rw [mem_locIntBallSubgroup]
      change Valued.v ((d : New.LocField u) * x.1) ≤ WithZero.exp (-(m : ℤ))
      rw [map_mul, hd]
      calc WithZero.exp (-(m : ℤ)) * Valued.v x.1 ≤ WithZero.exp (-(m : ℤ)) * 1 :=
            mul_le_mul_of_nonneg_left x.2 zero_le
        _ = WithZero.exp (-(m : ℤ)) := mul_one _
    · intro hy
      have hy_v : Valued.v y.1 ≤ WithZero.exp (-(m : ℤ)) := hy
      have hdiv_le : Valued.v (y.1 / (d : New.LocField u)) ≤ 1 := by
        rw [map_div₀, hd]
        calc Valued.v y.1 / WithZero.exp (-(m : ℤ))
            ≤ WithZero.exp (-(m : ℤ)) / WithZero.exp (-(m : ℤ)) :=
              div_le_div_of_nonneg_right hy_v zero_le
          _ = 1 := div_self WithZero.exp_ne_zero
      have hdiv_mem : y.1 / (d : New.LocField u) ∈ New.LocInt u := hdiv_le
      refine ⟨d * ⟨y.1 / (d : New.LocField u), hdiv_mem⟩, ⟨_, rfl⟩, Subtype.ext ?_⟩
      change (d : New.LocField u) * (y.1 / (d : New.LocField u)) = y.1
      field_simp [hd_ne]
  have he : (New.LocInt u ⧸ (AddMonoidHom.mulLeft d).range) ≃
      (locIntBallSubgroup u 0 ⧸
      (locIntBallSubgroup u (m : ℕ)).addSubgroupOf (locIntBallSubgroup u 0)) :=
    (addQuotientEquivOfAddEquiv eInt _).toEquiv.trans
      (QuotientAddGroup.quotientAddEquivOfEq hmap).toEquiv
  rw [Nat.card_congr he, card_locIntBall_quot]

def matMulAddHom {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    (R × R) →+ (R × R) where
  toFun p := (M 0 0 * p.1 + M 0 1 * p.2, M 1 0 * p.1 + M 1 1 * p.2)
  map_zero' := by simp
  map_add' p₁ p₂ := by ext <;> simp <;> ring

lemma matMulAddHom_mul {R : Type*} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R) :
    matMulAddHom (A * B) = (matMulAddHom A).comp (matMulAddHom B) := by
  ext p <;> simp [matMulAddHom, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma matMulAddHom_one {R : Type*} [CommRing R] :
    matMulAddHom (1 : Matrix (Fin 2) (Fin 2) R) = AddMonoidHom.id (R × R) := by
  ext p <;> simp [matMulAddHom]

end BaseCaseMatching

end Lib.HilbertGalois.QBCR
