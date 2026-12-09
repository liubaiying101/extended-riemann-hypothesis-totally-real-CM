module

public import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP10
public import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP12
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.LittleWedderburn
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
lemma exists_uniformizer_div (D : QuatAlg F) (v₀ : New.FinPlace F)
    (hram : ¬ D.IsSplitAtFinPlace v₀) [Fintype (New.ResField v₀)] :
    ∃ πD : maxLocalOrder D v₀ hram,
      Valued.v (quatNrd πD.1) = WithZero.exp (-1 : ℤ) ∧
      Nat.card (ResDiv D v₀ hram) = v₀.q ^ 2 := by
  have hq4 := (card_quot_varpi_order D v₀ hram).2
  have hle2 := card_ResDiv_le_sq D v₀ hram
  have hne : varpiAdd D v₀ hram ≠ mDivAdd D v₀ hram := by
    intro heq
    have hcard : Nat.card ((maxLocalOrder D v₀ hram) ⧸ varpiAdd D v₀ hram) =
        Nat.card (ResDiv D v₀ hram) :=
      Nat.card_congr (QuotientAddGroup.quotientAddEquivOfEq heq).toEquiv
    rw [hq4] at hcard
    have hq2 : 2 ≤ v₀.q := by
      have : 1 < Fintype.card (New.ResField v₀) := Fintype.one_lt_card
      rw [← Nat.card_eq_fintype_card, New.card_ResField] at this; omega
    have hlt : v₀.q ^ 2 < v₀.q ^ 4 := pow_lt_pow_right₀ hq2 (by omega)
    omega
  have hstrict : varpiAdd D v₀ hram < mDivAdd D v₀ hram :=
    lt_of_le_of_ne (varpiAdd_le_mDivAdd D v₀ hram) hne
  obtain ⟨πD, hπD_m, hπD_not⟩ := IsConcreteLE.exists_of_lt hstrict
  have hπD_lt : Valued.v (quatNrd πD.1) < 1 := hπD_m
  have hπD_le : Valued.v (quatNrd πD.1) ≤ WithZero.exp (-1 : ℤ) :=
    v_lt_one_iff_le_exp_neg_one v₀ |>.mp hπD_lt
  have hπD_gt : WithZero.exp (-2 : ℤ) < Valued.v (quatNrd πD.1) := by
    by_contra! hle
    exact hπD_not hle
  have hπD_val : Valued.v (quatNrd πD.1) = WithZero.exp (-1 : ℤ) := by
    apply le_antisymm hπD_le
    have hne0 : Valued.v (quatNrd πD.1) ≠ 0 := (lt_of_le_of_lt (by simp) hπD_gt).ne'
    obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp hne0
    rw [← hk, WithZero.exp, WithZero.coe_lt_coe] at hπD_gt
    have hgt : (-2 : ℤ) < Multiplicative.toAdd k := Multiplicative.toAdd_lt.mpr hπD_gt
    rw [← hk, WithZero.exp, WithZero.coe_le_coe]
    exact Multiplicative.toAdd_le.mp (by omega : (-1 : ℤ) ≤ Multiplicative.toAdd k)
  have hπD_ne : πD.1 ≠ 0 := fun h0 ↦ WithZero.exp_ne_zero (hπD_val.symm.trans (by simp [h0]))
  let πD_inv : D.atFinPlace v₀ := quatInv πD.1
  have hπD_inv_val : Valued.v (quatNrd πD_inv) = WithZero.exp (1 : ℤ) := by
    have hmul : πD_inv * πD.1 = 1 := quat_inv_mul D v₀ hram hπD_ne
    have hn : Valued.v (quatNrd πD_inv) * Valued.v (quatNrd πD.1) = 1 := by
      rw [← map_mul, ← map_mul, hmul, map_one, map_one]
    rw [hπD_val] at hn
    have heq : Valued.v (quatNrd πD_inv) = (WithZero.exp (-1 : ℤ))⁻¹ := eq_inv_of_mul_eq_one_left hn
    rwa [← WithZero.exp_neg, neg_neg] at heq
  let Tπ : (maxLocalOrder D v₀ hram) →+ (mDivAdd D v₀ hram) :=
    { toFun := fun x ↦ ⟨πD * x, by
        change Valued.v (quatNrd (πD.1 * x.1)) < 1
        rw [map_mul, map_mul, hπD_val]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left x.2 zero_le) (by simp)⟩
      map_zero' := Subtype.ext (mul_zero _)
      map_add' := fun a b ↦ Subtype.ext (mul_add _ _ _) }
  have hTπ_bij : Function.Bijective Tπ := by
    refine ⟨fun a b h ↦ Subtype.ext <| by
        have h' : πD.1 * a.1 = πD.1 * b.1 := congrArg (fun z : mDivAdd D v₀ hram ↦ z.1.1) h
        have h'' := congrArg (πD_inv * ·) h'
        rw [← mul_assoc, quat_inv_mul D v₀ hram hπD_ne, one_mul,
          ← mul_assoc, quat_inv_mul D v₀ hram hπD_ne, one_mul] at h''
        exact h'',
      fun y ↦ ?_⟩
    have hy_le : Valued.v (quatNrd y.1.1) ≤ WithZero.exp (-1 : ℤ) :=
      v_lt_one_iff_le_exp_neg_one v₀ |>.mp y.2
    refine ⟨⟨πD_inv * y.1.1, by
      change Valued.v (quatNrd (πD_inv * y.1.1)) ≤ 1
      rw [map_mul, map_mul, hπD_inv_val]
      calc WithZero.exp (1 : ℤ) * Valued.v (quatNrd y.1.1)
          ≤ WithZero.exp (1 : ℤ) * WithZero.exp (-1 : ℤ) := mul_le_mul_of_nonneg_left hy_le zero_le
        _ = 1 := by rw [← WithZero.exp_add]; simp⟩,
      Subtype.ext (Subtype.ext <| by
        change πD.1 * (πD_inv * y.1.1) = y.1.1
        rw [← mul_assoc, quat_mul_inv D v₀ hram hπD_ne, one_mul])⟩
  let e_div : ResDiv D v₀ hram ≃+ (mDivAdd D v₀ hram ⧸ (varpiAdd D v₀ hram).addSubgroupOf (mDivAdd D v₀ hram)) :=
    let q_hom : (maxLocalOrder D v₀ hram) →+
        (mDivAdd D v₀ hram ⧸ (varpiAdd D v₀ hram).addSubgroupOf (mDivAdd D v₀ hram)) :=
      (QuotientAddGroup.mk' _).comp Tπ
    have hq_surj : Function.Surjective q_hom :=
      (QuotientAddGroup.mk'_surjective _).comp hTπ_bij.2
    have hq_ker : q_hom.ker = mDivAdd D v₀ hram := by
      ext x
      rw [AddMonoidHom.mem_ker]
      change QuotientAddGroup.mk (Tπ x) = 0 ↔ x ∈ mDivAdd D v₀ hram
      rw [qag_eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
      change Valued.v (quatNrd (πD.1 * x.1)) ≤ WithZero.exp (-2 : ℤ) ↔ Valued.v (quatNrd x.1) < 1
      rw [map_mul, map_mul, hπD_val, v_lt_one_iff_le_exp_neg_one]
      constructor
      · intro hle
        have := mul_le_mul_of_nonneg_left hle (zero_le : 0 ≤ WithZero.exp (1 : ℤ))
        rwa [← mul_assoc, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero, one_mul,
          ← WithZero.exp_add] at this
      · intro hx
        calc WithZero.exp (-1 : ℤ) * Valued.v (quatNrd x.1)
            ≤ WithZero.exp (-1 : ℤ) * WithZero.exp (-1 : ℤ) := mul_le_mul_of_nonneg_left hx zero_le
          _ = WithZero.exp (-2 : ℤ) := by rw [← WithZero.exp_add]; norm_num
    (QuotientAddGroup.quotientAddEquivOfEq hq_ker).symm.trans
      (QuotientAddGroup.quotientKerEquivOfSurjective q_hom hq_surj)
  let _ : Finite (mDivAdd D v₀ hram ⧸ (varpiAdd D v₀ hram).addSubgroupOf (mDivAdd D v₀ hram)) :=
    Finite.of_equiv _ e_div.toEquiv
  obtain ⟨_, hidx⟩ := card_quot_add_mul (varpiAdd D v₀ hram) (mDivAdd D v₀ hram)
    (varpiAdd_le_mDivAdd D v₀ hram)
  rw [hq4, ← Nat.card_congr e_div.toEquiv, ← sq] at hidx
  have hcard_sq : Nat.card (ResDiv D v₀ hram) ^ 2 = (v₀.q ^ 2) ^ 2 := by
    rw [← hidx]; ring
  exact ⟨πD, hπD_val, Nat.pow_left_injective two_ne_zero hcard_sq⟩

omit [IsTotallyReal F] in
lemma quatNrd_sub_algebraMap_mul {K : Type*} [Field K] {a b : K} (q : ℍ[K, a, b]) (c : K) :
    quatTrd (algebraMap K ℍ[K, a, b] c * q) = c * quatTrd q := by
  simp [quatTrd, coe_quat_eq]; ring

omit [IsTotallyReal F] in
lemma quatTrd_sub_one_eq_star {K : Type*} [Field K] {a b : K} (q : ℍ[K, a, b]) :
    algebraMap K ℍ[K, a, b] (quatTrd q) = q + (algebraMap K ℍ[K, a, b] (quatTrd q) - q) := by
  abel

omit [IsTotallyReal F] in
lemma quatStar_mul {K : Type*} [Field K] {a b : K} (x y : ℍ[K, a, b]) :
    algebraMap K ℍ[K, a, b] (quatTrd (x * y)) - x * y =
      (algebraMap K ℍ[K, a, b] (quatTrd y) - y) * (algebraMap K ℍ[K, a, b] (quatTrd x) - x) := by
  apply QuaternionAlgebra.ext <;> simp [quatTrd, coe_quat_eq] <;> ring

omit [IsTotallyReal F] in
lemma quatNrd_neg (D : QuatAlg F) (v₀ : New.FinPlace F) (q : D.atFinPlace v₀) :
    quatNrd (-q) = quatNrd q := by
  simp [quatNrd]

omit [IsTotallyReal F] in
lemma quatInv_eq_sub_trd (D : QuatAlg F) (v₀ : New.FinPlace F) (q : D.atFinPlace v₀) :
    quatInv q = algebraMap (New.LocField v₀) (D.atFinPlace v₀) (quatNrd q)⁻¹ *
      (algebraMap (New.LocField v₀) (D.atFinPlace v₀) (quatTrd q) - q) := by
  have halg (c : New.LocField v₀) :
      algebraMap (New.LocField v₀) (D.atFinPlace v₀) c = ⟨c, 0, 0, 0⟩ := rfl
  dsimp [quatInv]
  have hstar : star q = algebraMap (New.LocField v₀) (D.atFinPlace v₀) (quatTrd q) - q := by
    rw [halg]
    apply QuaternionAlgebra.ext <;> simp [quatTrd]
    ring
  rw [hstar, Algebra.smul_def]
  rfl

lemma quatCoord_sub_eq {K : Type*} [Field K] {a b : K} (u v : ℍ[K, a, b]) (i : Fin 4) :
    quatCoord (u - v) i = quatCoord u i - quatCoord v i := by
  fin_cases i <;> rfl

lemma subgroup_mem_sup_of_normal {G : Type*} [Group G] (H K : Subgroup G)
    (hH : H.Normal) {x : G} :
    x ∈ H ⊔ K ↔ ∃ a ∈ H, ∃ b ∈ K, x = a * b := by
  let S : Subgroup G :=
    { carrier := {y | ∃ a ∈ H, ∃ b ∈ K, y = a * b}
      one_mem' := ⟨1, H.one_mem, 1, K.one_mem, (mul_one 1).symm⟩
      mul_mem' := by
        rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
        refine ⟨a₁ * (b₁ * a₂ * b₁⁻¹), H.mul_mem ha₁ (hH.conj_mem a₂ ha₂ b₁),
          b₁ * b₂, K.mul_mem hb₁ hb₂, by group⟩
      inv_mem' := by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        refine ⟨b⁻¹ * a⁻¹ * b, by simpa using hH.conj_mem a⁻¹ (H.inv_mem ha) b⁻¹,
          b⁻¹, K.inv_mem hb, by group⟩ }
  constructor
  · intro hx
    have hle : H ⊔ K ≤ S := sup_le (fun a ha ↦ ⟨a, ha, 1, K.one_mem, (mul_one a).symm⟩)
      (fun b hb ↦ ⟨1, H.one_mem, b, hb, (one_mul b).symm⟩)
    exact hle hx
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact (H ⊔ K).mul_mem (Subgroup.mem_sup_left ha) (Subgroup.mem_sup_right hb)

omit [IsTotallyReal F] in
lemma v_quatCoord_of_nrd_le (D : QuatAlg F) (v₀ : New.FinPlace F) (hram : ¬ D.IsSplitAtFinPlace v₀)
    {M : ℕ} (hM : ∀ u ∈ maxLocalOrder D v₀ hram, ∀ i : Fin 4, Valued.v (quatCoord u i) ≤ WithZero.exp (M : ℤ))
    {k : ℕ} {u : D.atFinPlace v₀} (hu : Valued.v (quatNrd u) ≤ WithZero.exp (-((2 * k : ℕ) : ℤ)))
    (i : Fin 4) :
    Valued.v (quatCoord u i) ≤ WithZero.exp ((M : ℤ) - k) := by
  let K := New.LocField v₀
  let ϖ : K := New.uniformizer v₀
  have hϖ_ne : ϖ ≠ 0 := Valued.v.zero_iff.not.mp (by rw [New.v_uniformizer]; simp)
  have hu' : algebraMap K (D.atFinPlace v₀) (ϖ⁻¹ ^ k) * u ∈ maxLocalOrder D v₀ hram := by
    change Valued.v (quatNrd (algebraMap K (D.atFinPlace v₀) (ϖ⁻¹ ^ k) * u)) ≤ 1
    rw [map_mul, quatNrd_algebraMap, map_mul, map_pow, map_pow, map_inv₀, New.v_uniformizer]
    have hexp : ((WithZero.exp (-1 : ℤ))⁻¹ ^ k) ^ 2 = WithZero.exp ((2 * k : ℕ) : ℤ) := by
      rw [← WithZero.exp_neg, neg_neg, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul]
      congr 1; simp
    rw [hexp]
    calc WithZero.exp ((2 * k : ℕ) : ℤ) * Valued.v (quatNrd u)
        ≤ WithZero.exp ((2 * k : ℕ) : ℤ) * WithZero.exp (-((2 * k : ℕ) : ℤ)) :=
          mul_le_mul_of_nonneg_left hu zero_le
      _ = 1 := by rw [← WithZero.exp_add]; simp
  have hbound := hM _ hu' i
  rw [← Algebra.smul_def, quatCoord_smul, map_mul, map_pow, map_inv₀, New.v_uniformizer] at hbound
  have hexp1 : (WithZero.exp (-1 : ℤ))⁻¹ ^ k = WithZero.exp (k : ℤ) := by
    rw [← WithZero.exp_neg, neg_neg, ← WithZero.exp_nsmul]; simp
  rw [hexp1] at hbound
  calc Valued.v (quatCoord u i) = WithZero.exp (-(k : ℤ)) * (WithZero.exp (k : ℤ) * Valued.v (quatCoord u i)) := by
        rw [← mul_assoc, ← WithZero.exp_add]; simp
    _ ≤ WithZero.exp (-(k : ℤ)) * WithZero.exp (M : ℤ) := mul_le_mul_of_nonneg_left hbound zero_le
    _ = WithZero.exp ((M : ℤ) - k) := by rw [← WithZero.exp_add]; congr 1; omega

end DivAlgLocalOrder

end Lib.HilbertGalois.LDM
