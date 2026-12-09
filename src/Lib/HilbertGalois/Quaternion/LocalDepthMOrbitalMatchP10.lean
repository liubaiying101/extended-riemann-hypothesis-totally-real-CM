module

public import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP09
import Lib.HilbertGalois.Quaternion.MaximalOrders
import Lib.HilbertGalois.Quaternion.OrderPatching
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LDM

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section DivAlgLocalOrder

omit [IsTotallyReal F] in
lemma maxLocalOrder_bdd (D : QuatAlg F) (v₀ : New.FinPlace F) (hram : ¬ D.IsSplitAtFinPlace v₀) :
    ∃ M : ℕ, ∀ u ∈ maxLocalOrder D v₀ hram, ∀ i : Fin 4, Valued.v (quatCoord u i) ≤ WithZero.exp (M : ℤ) := by
  let a := algebraMap F (New.LocField v₀) D.a
  let b := algebraMap F (New.LocField v₀) D.b
  let ϖ : New.LocField v₀ := New.uniformizer v₀
  have ha : a ≠ 0 := (map_ne_zero _).mpr D.ha
  have hb : b ≠ 0 := (map_ne_zero _).mpr D.hb
  obtain ⟨ma, hma⟩ := exists_nat_v_le_exp v₀ a
  obtain ⟨mb, hmb⟩ := exists_nat_v_le_exp v₀ b
  let e1 : D.atFinPlace v₀ := (⟨ϖ ^ ma, 0, 0, 0⟩ : D.atFinPlace v₀) * ⟨0, 1, 0, 0⟩
  let e2 : D.atFinPlace v₀ := (⟨ϖ ^ mb, 0, 0, 0⟩ : D.atFinPlace v₀) * ⟨0, 0, 1, 0⟩
  let e3 : D.atFinPlace v₀ := (⟨ϖ ^ (ma + mb), 0, 0, 0⟩ : D.atFinPlace v₀) * ⟨0, 0, 0, 1⟩
  have he1 : e1 ∈ maxLocalOrder D v₀ hram := by
    change Valued.v (quatNrd e1) ≤ 1
    have hn : quatNrd e1 = -(ϖ ^ (2 * ma) * a) := by
      dsimp [e1]; simp [quatNrd, a]; ring
    rw [hn, Valuation.map_neg, map_mul, map_pow, New.v_uniformizer]
    calc (WithZero.exp (-1 : ℤ)) ^ (2 * ma) * Valued.v a
        ≤ WithZero.exp (-((2 * ma : ℕ) : ℤ)) * WithZero.exp (ma : ℤ) := by
          rw [← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one]
          exact mul_le_mul_of_nonneg_left hma zero_le
      _ ≤ 1 := by rw [← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega
  have he2 : e2 ∈ maxLocalOrder D v₀ hram := by
    change Valued.v (quatNrd e2) ≤ 1
    have hn : quatNrd e2 = -(ϖ ^ (2 * mb) * b) := by
      dsimp [e2]; simp [quatNrd, b]; ring
    rw [hn, Valuation.map_neg, map_mul, map_pow, New.v_uniformizer]
    calc (WithZero.exp (-1 : ℤ)) ^ (2 * mb) * Valued.v b
        ≤ WithZero.exp (-((2 * mb : ℕ) : ℤ)) * WithZero.exp (mb : ℤ) := by
          rw [← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one]
          exact mul_le_mul_of_nonneg_left hmb zero_le
      _ ≤ 1 := by rw [← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega
  have he3 : e3 ∈ maxLocalOrder D v₀ hram := by
    change Valued.v (quatNrd e3) ≤ 1
    have hn : quatNrd e3 = ϖ ^ (2 * (ma + mb)) * a * b := by
      dsimp [e3]; simp [quatNrd, a, b]; ring
    rw [hn, map_mul, map_mul, map_pow, New.v_uniformizer]
    calc (WithZero.exp (-1 : ℤ)) ^ (2 * (ma + mb)) * Valued.v a * Valued.v b
        ≤ WithZero.exp (-((2 * (ma + mb) : ℕ) : ℤ)) * WithZero.exp (ma : ℤ) * WithZero.exp (mb : ℤ) := by
          rw [← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one]
          exact mul_le_mul' (mul_le_mul_of_nonneg_left hma zero_le) hmb
      _ ≤ 1 := by
          rw [← WithZero.exp_add, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega
  have h2ne : (2 : New.LocField v₀) ≠ 0 := two_ne_zero
  have hϖne : ϖ ≠ 0 := Valued.v.zero_iff.not.mp (by rw [New.v_uniformizer]; simp)
  obtain ⟨M0, hM0⟩ := exists_nat_exp_neg_le_v v₀ h2ne
  obtain ⟨M1, hM1⟩ := exists_nat_exp_neg_le_v v₀ (mul_ne_zero h2ne (mul_ne_zero (pow_ne_zero ma hϖne) ha))
  obtain ⟨M2, hM2⟩ := exists_nat_exp_neg_le_v v₀ (mul_ne_zero h2ne (mul_ne_zero (pow_ne_zero mb hϖne) hb))
  obtain ⟨M3, hM3⟩ := exists_nat_exp_neg_le_v v₀
    (mul_ne_zero (neg_ne_zero.mpr h2ne) (mul_ne_zero (pow_ne_zero (ma + mb) hϖne) (mul_ne_zero ha hb)))
  let M := max (max M0 M1) (max M2 M3)
  refine ⟨M, fun u hu i ↦ ?_⟩
  have htr0 : Valued.v (quatTrd u) ≤ 1 := v_quatTrd_le_of_v_quatNrd_le D v₀ hram hu
  have htr1 : Valued.v (quatTrd (e1 * u)) ≤ 1 :=
    v_quatTrd_le_of_v_quatNrd_le D v₀ hram ((maxLocalOrder D v₀ hram).mul_mem he1 hu)
  have htr2 : Valued.v (quatTrd (e2 * u)) ≤ 1 :=
    v_quatTrd_le_of_v_quatNrd_le D v₀ hram ((maxLocalOrder D v₀ hram).mul_mem he2 hu)
  have htr3 : Valued.v (quatTrd (e3 * u)) ≤ 1 :=
    v_quatTrd_le_of_v_quatNrd_le D v₀ hram ((maxLocalOrder D v₀ hram).mul_mem he3 hu)
  have hdiv_le {c x : New.LocField v₀} {Mc : ℕ} (hMc : Mc ≤ M)
      (hc : WithZero.exp (-(Mc : ℤ)) ≤ Valued.v c)
      (hcx : Valued.v (c * x) ≤ 1) : Valued.v x ≤ WithZero.exp (M : ℤ) := by
    have hc_pos : 0 < WithZero.exp (-(Mc : ℤ)) := by simp
    have hc_ne : Valued.v c ≠ 0 := (lt_of_lt_of_le hc_pos hc).ne'
    rw [map_mul] at hcx
    calc Valued.v x = (Valued.v c)⁻¹ * (Valued.v c * Valued.v x) := by
          rw [← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
      _ ≤ (WithZero.exp (-(Mc : ℤ)))⁻¹ * 1 :=
          mul_le_mul' ((inv_le_inv₀ (pos_iff_ne_zero.mpr hc_ne) hc_pos).mpr hc) hcx
      _ = WithZero.exp (Mc : ℤ) := by rw [mul_one, ← WithZero.exp_neg, neg_neg]
      _ ≤ WithZero.exp (M : ℤ) := WithZero.exp_le_exp.mpr (by omega)
  fin_cases i
  · exact hdiv_le (by omega) hM0 (by simpa [quatCoord, quatTrd] using htr0)
  · exact hdiv_le (by omega) hM1 (by
      have heq : quatTrd (e1 * u) = 2 * (ϖ ^ ma * a) * u.imI := by
        dsimp [e1]; simp [quatTrd, a]; ring
      rw [heq] at htr1; simpa [quatCoord] using htr1)
  · exact hdiv_le (by omega) hM2 (by
      have heq : quatTrd (e2 * u) = 2 * (ϖ ^ mb * b) * u.imJ := by
        dsimp [e2]; simp [quatTrd, b]; ring
      rw [heq] at htr2; simpa [quatCoord] using htr2)
  · exact hdiv_le (by omega) hM3 (by
      have heq : quatTrd (e3 * u) = -2 * (ϖ ^ (ma + mb) * (a * b)) * u.imK := by
        dsimp [e3]; simp [quatTrd, a, b]; ring
      rw [heq] at htr3; simpa [quatCoord] using htr3)

omit [IsTotallyReal F] in
lemma localOrder_eq_maxLocalOrder (D : QuatAlg F) (𝒪 : D.QuatOrder)
    (hmax : D.IsMaximalOrder 𝒪) (v₀ : New.FinPlace F) (hram : ¬ D.IsSplitAtFinPlace v₀) :
    D.localOrder 𝒪 v₀ = maxLocalOrder D v₀ hram := by
  classical
  have hle_max : D.localOrder 𝒪 v₀ ≤ maxLocalOrder D v₀ hram := by
    refine Subring.closure_le.mpr fun x hx ↦ ?_
    rcases hx with ⟨r, rfl⟩ | ⟨a, ha, rfl⟩
    · change Valued.v (quatNrd (algebraMap (New.LocField v₀) (D.atFinPlace v₀) (r : New.LocField v₀))) ≤ 1
      rw [quatNrd_algebraMap, map_pow]
      exact pow_le_one₀ zero_le (New.mem_LocInt.mp r.property)
    · change Valued.v (quatNrd (quatMap (algebraMap F (New.LocField v₀)) a)) ≤ 1
      obtain ⟨n₀, hn₀⟩ := (D.order_trd_nrd_mem_int 𝒪 ha).2
      have hnrd : quatNrd (quatMap (algebraMap F (New.LocField v₀)) a) =
          algebraMap (𝓞 F) (New.LocField v₀) n₀ := by
        have h : quatNrd (quatMap (algebraMap F (New.LocField v₀)) a) =
            algebraMap F (New.LocField v₀) (D.nrd a) := by
          rcases a with ⟨a₀, a₁, a₂, a₃⟩; simp [quatNrd, quatMap]
        rw [h, ← hn₀]
        rfl
      rw [hnrd]
      exact New.mem_LocInt.mp (algebraMap (𝓞 F) (New.LocInt v₀) n₀).property
  let L (w : New.FinPlace F) : Subring (D.atFinPlace w) :=
    if h : w = v₀ then h ▸ maxLocalOrder D v₀ hram else D.localOrder 𝒪 w
  obtain ⟨𝒪', h𝒪'C, h𝒪'loc⟩ := exists_patchedOrder_aux D 𝒪 {v₀} L
    (fun w hw ↦ dite_eq_right (Finset.notMem_singleton.mp hw))
    (fun w hw r ↦ by
      rcases Finset.mem_singleton.mp hw with rfl
      dsimp only [L]; rw [dite_eq_left rfl]
      change Valued.v (quatNrd (algebraMap (New.LocField w) (D.atFinPlace w) (r : New.LocField w))) ≤ 1
      rw [quatNrd_algebraMap, map_pow]
      exact pow_le_one₀ zero_le (New.mem_LocInt.mp r.property))
    (fun w hw ↦ by
      rcases Finset.mem_singleton.mp hw with rfl
      simpa [L] using maxLocalOrder_open D w hram)
    (fun w hw ↦ by
      rcases Finset.mem_singleton.mp hw with rfl
      simpa [L] using maxLocalOrder_bdd D w hram)
  have hle : 𝒪.carrier ≤ 𝒪'.carrier := fun x hx ↦ by
    change x ∈ (𝒪'.carrier : Set D.Carrier); rw [h𝒪'C]; intro w
    by_cases hw : w = v₀
    · subst hw; dsimp only [L]; rw [dite_eq_left rfl]
      exact hle_max (Subring.subset_closure (Or.inr ⟨x, hx, rfl⟩))
    · dsimp only [L]; rw [dite_eq_right hw]
      exact Subring.subset_closure (Or.inr ⟨x, hx, rfl⟩)
  have heq : 𝒪'.carrier = 𝒪.carrier := le_antisymm (hmax 𝒪' hle) hle
  have h1 := h𝒪'loc v₀
  rw [show D.localOrder 𝒪' v₀ = D.localOrder 𝒪 v₀ from by simp [QuatAlg.localOrder, heq],
    show L v₀ = maxLocalOrder D v₀ hram from dite_eq_left rfl] at h1
  exact h1

omit [IsTotallyReal F] in
lemma withZero_mul_lt_one_of_le_of_lt {x y : WithZero (Multiplicative ℤ)}
    (hx : x ≤ 1) (hy : y < 1) : x * y < 1 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · rcases eq_or_ne y 0 with rfl | hy0
    · simp
    · obtain ⟨kx, hkx⟩ := WithZero.ne_zero_iff_exists.mp hx0
      obtain ⟨ky, hky⟩ := WithZero.ne_zero_iff_exists.mp hy0
      rw [← hkx, ← hky, ← WithZero.coe_mul, ← WithZero.coe_one, WithZero.coe_lt_coe]
      change Multiplicative.toAdd (kx * ky) < 0
      rw [toAdd_mul]
      have hx' : Multiplicative.toAdd kx ≤ 0 := by
        have := WithZero.coe_le_coe.mp (hkx ▸ hx : (kx : WithZero (Multiplicative ℤ)) ≤ 1)
        exact Multiplicative.toAdd_le.mpr this
      have hy' : Multiplicative.toAdd ky < 0 := by
        have := WithZero.coe_lt_coe.mp (hky ▸ hy : (ky : WithZero (Multiplicative ℤ)) < 1)
        exact Multiplicative.toAdd_lt.mpr this
      omega

def mDivAdd (D : QuatAlg F) (v₀ : New.FinPlace F) (hram : ¬ D.IsSplitAtFinPlace v₀) :
    AddSubgroup (maxLocalOrder D v₀ hram) where
  carrier := {x | Valued.v (quatNrd x.1) < 1}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change Valued.v (quatNrd (x.1 + y.1)) < 1
    rw [quatNrd_add]
    refine (Valuation.map_add _ _ _).trans_lt (max_lt ((Valuation.map_add _ _ _).trans_lt (max_lt hx hy)) ?_)
    refine v_quatTrd_lt_of_v_quatNrd_lt D v₀ hram ?_
    rw [map_mul, quatNrd_star, map_mul]
    exact withZero_mul_lt_one_of_le_of_lt hx.le hy
  neg_mem' {x} hx := by
    change Valued.v (quatNrd (-x.1)) < 1
    simpa [quatNrd] using hx

abbrev ResDiv (D : QuatAlg F) (v₀ : New.FinPlace F) (hram : ¬ D.IsSplitAtFinPlace v₀) :
    Type _ :=
  (maxLocalOrder D v₀ hram) ⧸ (mDivAdd D v₀ hram)

omit [IsTotallyReal F] in
lemma mDiv_mul_left (D : QuatAlg F) (v₀ : New.FinPlace F) (hram : ¬ D.IsSplitAtFinPlace v₀)
    (a b : maxLocalOrder D v₀ hram) (hb : b ∈ mDivAdd D v₀ hram) :
    a * b ∈ mDivAdd D v₀ hram := by
  change Valued.v (quatNrd (a.1 * b.1)) < 1
  rw [map_mul, map_mul]
  exact withZero_mul_lt_one_of_le_of_lt a.2 hb

omit [IsTotallyReal F] in
lemma mDiv_mul_right (D : QuatAlg F) (v₀ : New.FinPlace F) (hram : ¬ D.IsSplitAtFinPlace v₀)
    (a b : maxLocalOrder D v₀ hram) (ha : a ∈ mDivAdd D v₀ hram) :
    a * b ∈ mDivAdd D v₀ hram := by
  change Valued.v (quatNrd (a.1 * b.1)) < 1
  rw [map_mul, map_mul, mul_comm]
  exact withZero_mul_lt_one_of_le_of_lt b.2 ha

omit [IsTotallyReal F] in
lemma resDivMul_wd (D : QuatAlg F) (v₀ : New.FinPlace F) (hram : ¬ D.IsSplitAtFinPlace v₀)
    {a₁ a₂ b₁ b₂ : maxLocalOrder D v₀ hram}
    (ha : (QuotientAddGroup.leftRel (mDivAdd D v₀ hram)) a₁ a₂)
    (hb : (QuotientAddGroup.leftRel (mDivAdd D v₀ hram)) b₁ b₂) :
    (QuotientAddGroup.leftRel (mDivAdd D v₀ hram)) (a₁ * b₁) (a₂ * b₂) := by
  have ha' : -a₁ + a₂ ∈ mDivAdd D v₀ hram := QuotientAddGroup.leftRel_apply.mp ha
  have hb' : -b₁ + b₂ ∈ mDivAdd D v₀ hram := QuotientAddGroup.leftRel_apply.mp hb
  rw [QuotientAddGroup.leftRel_apply]
  change -(a₁ * b₁) + a₂ * b₂ ∈ mDivAdd D v₀ hram
  have heq : -(a₁ * b₁) + a₂ * b₂ = (-a₁ + a₂) * b₁ + a₂ * (-b₁ + b₂) := by
    rw [add_mul, mul_add, neg_mul, mul_neg]
    abel
  rw [heq]
  exact (mDivAdd D v₀ hram).add_mem
    (mDiv_mul_right D v₀ hram _ _ ha') (mDiv_mul_left D v₀ hram _ _ hb')

def resDivInvFun {D : QuatAlg F} {v₀ : New.FinPlace F} (hram : ¬ D.IsSplitAtFinPlace v₀)
    (a : maxLocalOrder D v₀ hram) : ResDiv D v₀ hram :=
  if h : a ∈ mDivAdd D v₀ hram then 0
  else QuotientAddGroup.mk ⟨quatInv a.1, by
    change Valued.v (quatNrd (quatInv a.1)) ≤ 1
    have ha_le : Valued.v (quatNrd a.1) ≤ 1 := a.2
    have ha_eq : Valued.v (quatNrd a.1) = 1 := le_antisymm ha_le (not_lt.mp h)
    have ha_ne : a.1 ≠ 0 := fun h0 ↦ by simp [h0] at ha_eq
    have hmul : quatInv a.1 * a.1 = 1 := quat_inv_mul D v₀ hram ha_ne
    have hn : Valued.v (quatNrd (quatInv a.1)) * Valued.v (quatNrd a.1) = 1 := by
      rw [← map_mul, ← map_mul, hmul, map_one, map_one]
    rw [ha_eq, mul_one] at hn; exact hn.le⟩

omit [IsTotallyReal F] in
lemma resDivInv_wd (D : QuatAlg F) (v₀ : New.FinPlace F) (hram : ¬ D.IsSplitAtFinPlace v₀)
    {a₁ a₂ : maxLocalOrder D v₀ hram}
    (hrel : (QuotientAddGroup.leftRel (mDivAdd D v₀ hram)) a₁ a₂) :
    resDivInvFun hram a₁ = resDivInvFun hram a₂ := by
  have hrel' : -a₁ + a₂ ∈ mDivAdd D v₀ hram := QuotientAddGroup.leftRel_apply.mp hrel
  by_cases h1 : a₁ ∈ mDivAdd D v₀ hram
  · have h2 : a₂ ∈ mDivAdd D v₀ hram := by
      have heq : a₂ = a₁ + (-a₁ + a₂) := by abel
      rw [heq]; exact (mDivAdd D v₀ hram).add_mem h1 hrel'
    simp [resDivInvFun, h1, h2]
  · have h2 : a₂ ∉ mDivAdd D v₀ hram := fun h2' ↦ h1 <| by
      have heq : a₁ = a₂ - (-a₁ + a₂) := by abel
      rw [heq]; exact (mDivAdd D v₀ hram).sub_mem h2' hrel'
    dsimp [resDivInvFun]
    rw [dite_eq_right h1, dite_eq_right h2, QuotientAddGroup.eq]
    have h1le : Valued.v (quatNrd a₁.1) ≤ 1 := a₁.2
    have h2le : Valued.v (quatNrd a₂.1) ≤ 1 := a₂.2
    have h1eq : Valued.v (quatNrd a₁.1) = 1 := le_antisymm h1le (not_lt.mp h1)
    have h2eq : Valued.v (quatNrd a₂.1) = 1 := le_antisymm h2le (not_lt.mp h2)
    have h1ne : a₁.1 ≠ 0 := fun h0 ↦ by simp [h0] at h1eq
    have h2ne : a₂.1 ≠ 0 := fun h0 ↦ by simp [h0] at h2eq
    change Valued.v (quatNrd (-quatInv a₁.1 + quatInv a₂.1)) < 1
    have hid' : -quatInv a₁.1 + quatInv a₂.1 = quatInv a₂.1 * (a₁.1 - a₂.1) * quatInv a₁.1 := by
      have hid'' : quatInv a₂.1 * (a₁.1 - a₂.1) * quatInv a₁.1 = -quatInv a₁.1 + quatInv a₂.1 := by
        calc quatInv a₂.1 * (a₁.1 - a₂.1) * quatInv a₁.1
            = (quatInv a₂.1 * a₁.1 - quatInv a₂.1 * a₂.1) * quatInv a₁.1 := by rw [mul_sub]
          _ = (quatInv a₂.1 * a₁.1 - 1) * quatInv a₁.1 := by rw [quat_inv_mul D v₀ hram h2ne]
          _ = quatInv a₂.1 * (a₁.1 * quatInv a₁.1) - quatInv a₁.1 := by
              rw [sub_mul, one_mul, mul_assoc]
          _ = quatInv a₂.1 * 1 - quatInv a₁.1 := by rw [quat_mul_inv D v₀ hram h1ne]
          _ = -quatInv a₁.1 + quatInv a₂.1 := by rw [mul_one, sub_eq_neg_add]
      exact hid''.symm
    rw [hid', map_mul, map_mul, map_mul, map_mul]
    have hi1 : Valued.v (quatNrd (quatInv a₁.1)) = 1 := by
      have := congrArg (fun z ↦ Valued.v (quatNrd z)) (quat_inv_mul D v₀ hram h1ne)
      rw [map_mul, map_mul, h1eq, mul_one, map_one, map_one] at this; exact this
    have hi2 : Valued.v (quatNrd (quatInv a₂.1)) = 1 := by
      have := congrArg (fun z ↦ Valued.v (quatNrd z)) (quat_inv_mul D v₀ hram h2ne)
      rw [map_mul, map_mul, h2eq, mul_one, map_one, map_one] at this; exact this
    rw [hi1, hi2, mul_one, one_mul]
    have hsub : Valued.v (quatNrd (-a₁.1 + a₂.1)) < 1 := hrel'
    have hneg (z : D.atFinPlace v₀) : quatNrd (-z) = quatNrd z := by simp [quatNrd]
    have heq : quatNrd (a₁.1 - a₂.1) = quatNrd (-a₁.1 + a₂.1) := by
      rw [show a₁.1 - a₂.1 = -(-a₁.1 + a₂.1) from by abel, hneg]
    change Valued.v (quatNrd (a₁.1 - a₂.1)) < 1
    rw [heq]; exact hsub

def resDivMul {D : QuatAlg F} {v₀ : New.FinPlace F} (hram : ¬ D.IsSplitAtFinPlace v₀) :
    ResDiv D v₀ hram → ResDiv D v₀ hram → ResDiv D v₀ hram :=
  Quotient.map₂ (· * ·) (fun _ _ ha _ _ hb ↦ resDivMul_wd D v₀ hram ha hb)

def resDivInv {D : QuatAlg F} {v₀ : New.FinPlace F} (hram : ¬ D.IsSplitAtFinPlace v₀)
    (x : ResDiv D v₀ hram) : ResDiv D v₀ hram :=
  Quotient.liftOn' x (resDivInvFun hram) (fun _ _ h ↦ resDivInv_wd D v₀ hram h)

instance instRingResDiv (D : QuatAlg F) (v₀ : New.FinPlace F)
    (hram : ¬ D.IsSplitAtFinPlace v₀) : Ring (ResDiv D v₀ hram) :=
  { (inferInstance : AddCommGroup (ResDiv D v₀ hram)) with
    one := QuotientAddGroup.mk 1
    mul := resDivMul hram
    left_distrib a b c := by
      induction a using Quotient.inductionOn'
      induction b using Quotient.inductionOn'
      induction c using Quotient.inductionOn'
      exact congrArg QuotientAddGroup.mk (mul_add _ _ _)
    right_distrib a b c := by
      induction a using Quotient.inductionOn'
      induction b using Quotient.inductionOn'
      induction c using Quotient.inductionOn'
      exact congrArg QuotientAddGroup.mk (add_mul _ _ _)
    zero_mul a := by
      induction a using Quotient.inductionOn'
      exact congrArg QuotientAddGroup.mk (zero_mul _)
    mul_zero a := by
      induction a using Quotient.inductionOn'
      exact congrArg QuotientAddGroup.mk (mul_zero _)
    mul_assoc a b c := by
      induction a using Quotient.inductionOn'
      induction b using Quotient.inductionOn'
      induction c using Quotient.inductionOn'
      exact congrArg QuotientAddGroup.mk (mul_assoc _ _ _)
    one_mul a := by
      induction a using Quotient.inductionOn'
      exact congrArg QuotientAddGroup.mk (one_mul _)
    mul_one a := by
      induction a using Quotient.inductionOn'
      exact congrArg QuotientAddGroup.mk (mul_one _) }

instance instDivisionRingResDiv (D : QuatAlg F) (v₀ : New.FinPlace F)
    (hram : ¬ D.IsSplitAtFinPlace v₀) : DivisionRing (ResDiv D v₀ hram) :=
  { instRingResDiv D v₀ hram with
    inv := resDivInv hram
    exists_pair_ne := ⟨0, QuotientAddGroup.mk 1, fun h ↦ by
      have hmem : (1 : maxLocalOrder D v₀ hram) ∈ mDivAdd D v₀ hram := by
        have := QuotientAddGroup.eq.mp h.symm
        simpa using this
      change Valued.v (quatNrd (1 : D.atFinPlace v₀)) < 1 at hmem
      simp at hmem⟩
    mul_inv_cancel a ha := by
      induction a using Quotient.inductionOn' with | _ a =>
      have hna : a ∉ mDivAdd D v₀ hram := fun hm ↦ ha (QuotientAddGroup.eq.mpr (by simpa using hm))
      change resDivMul hram (QuotientAddGroup.mk a) (resDivInv hram (QuotientAddGroup.mk a)) =
        QuotientAddGroup.mk 1
      dsimp [resDivInv, resDivInvFun, resDivMul]
      rw [dite_eq_right hna]
      apply congrArg QuotientAddGroup.mk
      apply Subtype.ext
      have ha_le : Valued.v (quatNrd a.1) ≤ 1 := a.2
      have ha_eq : Valued.v (quatNrd a.1) = 1 := le_antisymm ha_le (not_lt.mp hna)
      have ha_ne : a.1 ≠ 0 := fun h0 ↦ by simp [h0] at ha_eq
      exact quat_mul_inv D v₀ hram ha_ne
    inv_zero := by
      change resDivInv hram (QuotientAddGroup.mk 0) = 0
      dsimp [resDivInv, resDivInvFun]
      exact dite_eq_left (mDivAdd D v₀ hram).zero_mem
    nnratCast q := ((q.num : ℕ) : ResDiv D v₀ hram) * resDivInv hram ((q.den : ℕ) : ResDiv D v₀ hram)
    ratCast q := ((q.num : ℤ) : ResDiv D v₀ hram) * resDivInv hram ((q.den : ℕ) : ResDiv D v₀ hram)
    nnratCast_def _ := rfl
    ratCast_def _ := rfl
    nnqsmul q x := ((q.num : ℕ) : ResDiv D v₀ hram) * resDivInv hram ((q.den : ℕ) : ResDiv D v₀ hram) * x
    qsmul q x := ((q.num : ℤ) : ResDiv D v₀ hram) * resDivInv hram ((q.den : ℕ) : ResDiv D v₀ hram) * x
    nnqsmul_def _ _ := rfl
    qsmul_def _ _ := rfl }

def locIntToMaxOrder (D : QuatAlg F) (v₀ : New.FinPlace F)
    (hram : ¬ D.IsSplitAtFinPlace v₀) : New.LocInt v₀ →+* maxLocalOrder D v₀ hram where
  toFun r := ⟨algebraMap (New.LocField v₀) (D.atFinPlace v₀) (r : New.LocField v₀), by
    change Valued.v (quatNrd (algebraMap (New.LocField v₀) (D.atFinPlace v₀) (r : New.LocField v₀))) ≤ 1
    rw [quatNrd_algebraMap, map_pow]
    exact pow_le_one₀ zero_le (New.mem_LocInt.mp r.property)⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (by simp [map_mul])
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (by simp [map_add])

lemma qag_eq_zero_iff {G : Type*} [AddCommGroup G] (H : AddSubgroup G) (x : G) :
    (QuotientAddGroup.mk x : G ⧸ H) = 0 ↔ x ∈ H :=
  QuotientAddGroup.eq_zero_iff x

end DivAlgLocalOrder

end Lib.HilbertGalois.LDM
