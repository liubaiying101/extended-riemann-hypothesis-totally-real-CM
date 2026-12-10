module

public import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP10
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LDM

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section DivAlgLocalOrder

def resFieldToResDiv (D : QuatAlg F) (v₀ : New.FinPlace F)
    (hram : ¬ D.IsSplitAtFinPlace v₀) : New.ResField v₀ →+* ResDiv D v₀ hram :=
  Ideal.Quotient.lift (IsLocalRing.maximalIdeal (New.LocInt v₀))
    ({ toFun r := QuotientAddGroup.mk (locIntToMaxOrder D v₀ hram r)
       map_one' := rfl
       map_mul' a b := by
         change QuotientAddGroup.mk (locIntToMaxOrder D v₀ hram (a * b)) =
           resDivMul hram (QuotientAddGroup.mk _) (QuotientAddGroup.mk _)
         rw [map_mul]; rfl
       map_zero' := rfl
       map_add' a b := by
         rw [map_add]; rfl } : New.LocInt v₀ →+* ResDiv D v₀ hram)
    (fun a ha ↦ by
      change QuotientAddGroup.mk (locIntToMaxOrder D v₀ hram a) = 0
      rw [qag_eq_zero_iff]
      change Valued.v (quatNrd (algebraMap (New.LocField v₀) (D.atFinPlace v₀) (a : New.LocField v₀))) < 1
      rw [quatNrd_algebraMap, map_pow]
      have hres : IsLocalRing.residue (New.LocInt v₀) a = 0 := (IsLocalRing.residue_eq_zero_iff a).mpr ha
      have ha_lt : Valued.v (a : New.LocField v₀) < 1 := (residue_eq_zero_iff_v_lt_one a).mp hres
      exact pow_lt_one₀ zero_le ha_lt two_ne_zero)

def varpiAdd (D : QuatAlg F) (v₀ : New.FinPlace F) (hram : ¬ D.IsSplitAtFinPlace v₀) :
    AddSubgroup (maxLocalOrder D v₀ hram) where
  carrier := {x | Valued.v (quatNrd x.1) ≤ WithZero.exp (-2 : ℤ)}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change Valued.v (quatNrd (x.1 + y.1)) ≤ WithZero.exp (-2 : ℤ)
    let ϖ : New.LocField v₀ := New.uniformizer v₀
    have hϖ_ne : ϖ ≠ 0 := Valued.v.zero_iff.not.mp (by rw [New.v_uniformizer]; simp)
    let x' : D.atFinPlace v₀ := algebraMap (New.LocField v₀) (D.atFinPlace v₀) ϖ⁻¹ * x.1
    let y' : D.atFinPlace v₀ := algebraMap (New.LocField v₀) (D.atFinPlace v₀) ϖ⁻¹ * y.1
    have hexp : (WithZero.exp (-1 : ℤ))⁻¹ ^ 2 = WithZero.exp (2 : ℤ) := by
      rw [← WithZero.exp_neg, neg_neg, ← WithZero.exp_nsmul]; rfl
    have hx' : x' ∈ maxLocalOrder D v₀ hram := by
      change Valued.v (quatNrd x') ≤ 1
      rw [map_mul, quatNrd_algebraMap, map_mul, map_pow, map_inv₀, New.v_uniformizer, hexp]
      calc WithZero.exp (2 : ℤ) * Valued.v (quatNrd x.1)
          ≤ WithZero.exp (2 : ℤ) * WithZero.exp (-2 : ℤ) := mul_le_mul_of_nonneg_left hx zero_le
        _ = 1 := by rw [← WithZero.exp_add]; simp
    have hy' : y' ∈ maxLocalOrder D v₀ hram := by
      change Valued.v (quatNrd y') ≤ 1
      rw [map_mul, quatNrd_algebraMap, map_mul, map_pow, map_inv₀, New.v_uniformizer, hexp]
      calc WithZero.exp (2 : ℤ) * Valued.v (quatNrd y.1)
          ≤ WithZero.exp (2 : ℤ) * WithZero.exp (-2 : ℤ) := mul_le_mul_of_nonneg_left hy zero_le
        _ = 1 := by rw [← WithZero.exp_add]; simp
    have hsum := (maxLocalOrder D v₀ hram).add_mem hx' hy'
    change Valued.v (quatNrd (x' + y')) ≤ 1 at hsum
    have h1 : algebraMap (New.LocField v₀) (D.atFinPlace v₀) ϖ * x' = x.1 := by
      dsimp [x']
      have hmul : algebraMap (New.LocField v₀) (D.atFinPlace v₀) ϖ *
          algebraMap (New.LocField v₀) (D.atFinPlace v₀) ϖ⁻¹ = 1 := by
        rw [← (algebraMap (New.LocField v₀) (D.atFinPlace v₀)).map_mul, mul_inv_cancel₀ hϖ_ne, map_one]
      change (algebraMap (New.LocField v₀) (D.atFinPlace v₀) ϖ *
        (algebraMap (New.LocField v₀) (D.atFinPlace v₀) ϖ⁻¹ * x.1)) = x.1
      rw [← mul_assoc, hmul, one_mul]
    have h2 : algebraMap (New.LocField v₀) (D.atFinPlace v₀) ϖ * y' = y.1 := by
      dsimp [y']
      have hmul : algebraMap (New.LocField v₀) (D.atFinPlace v₀) ϖ *
          algebraMap (New.LocField v₀) (D.atFinPlace v₀) ϖ⁻¹ = 1 := by
        rw [← (algebraMap (New.LocField v₀) (D.atFinPlace v₀)).map_mul, mul_inv_cancel₀ hϖ_ne, map_one]
      change (algebraMap (New.LocField v₀) (D.atFinPlace v₀) ϖ *
        (algebraMap (New.LocField v₀) (D.atFinPlace v₀) ϖ⁻¹ * y.1)) = y.1
      rw [← mul_assoc, hmul, one_mul]
    have heq : x.1 + y.1 = algebraMap (New.LocField v₀) (D.atFinPlace v₀) ϖ * (x' + y') := by
      rw [mul_add, h1, h2]
    rw [heq, map_mul, quatNrd_algebraMap, map_mul, map_pow, New.v_uniformizer]
    calc (WithZero.exp (-1 : ℤ)) ^ 2 * Valued.v (quatNrd (x' + y'))
        ≤ WithZero.exp (-2 : ℤ) * 1 := by
          rw [← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one]
          exact mul_le_mul_of_nonneg_left hsum zero_le
      _ = WithZero.exp (-2 : ℤ) := mul_one _
  neg_mem' {x} hx := by
    change Valued.v (quatNrd (-x.1)) ≤ WithZero.exp (-2 : ℤ)
    simpa [quatNrd] using hx

omit [IsTotallyReal F] in
lemma mem_varpiAdd_iff_exists (D : QuatAlg F) (v₀ : New.FinPlace F)
    (hram : ¬ D.IsSplitAtFinPlace v₀) (x : maxLocalOrder D v₀ hram) :
    x ∈ varpiAdd D v₀ hram ↔
      ∃ y : maxLocalOrder D v₀ hram,
        x.1 = algebraMap (New.LocField v₀) (D.atFinPlace v₀) (New.uniformizer v₀ : New.LocField v₀) * y.1 := by
  let ϖ : New.LocField v₀ := New.uniformizer v₀
  have hϖ_ne : ϖ ≠ 0 := Valued.v.zero_iff.not.mp (by rw [New.v_uniformizer]; simp)
  constructor
  · intro hx
    refine ⟨⟨algebraMap (New.LocField v₀) (D.atFinPlace v₀) ϖ⁻¹ * x.1, ?_⟩, ?_⟩
    · change Valued.v (quatNrd (algebraMap (New.LocField v₀) (D.atFinPlace v₀) ϖ⁻¹ * x.1)) ≤ 1
      have hexp : (WithZero.exp (-1 : ℤ))⁻¹ ^ 2 = WithZero.exp (2 : ℤ) := by
        rw [← WithZero.exp_neg, neg_neg, ← WithZero.exp_nsmul]; rfl
      rw [map_mul, quatNrd_algebraMap, map_mul, map_pow, map_inv₀, New.v_uniformizer, hexp]
      calc WithZero.exp (2 : ℤ) * Valued.v (quatNrd x.1)
          ≤ WithZero.exp (2 : ℤ) * WithZero.exp (-2 : ℤ) := mul_le_mul_of_nonneg_left hx zero_le
        _ = 1 := by rw [← WithZero.exp_add]; simp
    · change x.1 = algebraMap (New.LocField v₀) (D.atFinPlace v₀) ϖ *
        (algebraMap (New.LocField v₀) (D.atFinPlace v₀) ϖ⁻¹ * x.1)
      rw [← Algebra.smul_def, ← Algebra.smul_def, smul_smul, mul_inv_cancel₀ hϖ_ne, one_smul]
  · rintro ⟨y, hy⟩
    change Valued.v (quatNrd x.1) ≤ WithZero.exp (-2 : ℤ)
    rw [hy, map_mul, quatNrd_algebraMap, map_mul, map_pow, New.v_uniformizer]
    calc (WithZero.exp (-1 : ℤ)) ^ 2 * Valued.v (quatNrd y.1)
        ≤ WithZero.exp (-2 : ℤ) * 1 := by
          rw [← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one]
          exact mul_le_mul_of_nonneg_left y.2 zero_le
      _ = WithZero.exp (-2 : ℤ) := mul_one _

omit [IsTotallyReal F] in
lemma varpiAdd_le_mDivAdd (D : QuatAlg F) (v₀ : New.FinPlace F) (hram : ¬ D.IsSplitAtFinPlace v₀) :
    varpiAdd D v₀ hram ≤ mDivAdd D v₀ hram := fun x hx ↦ by
  have hlt : WithZero.exp (-2 : ℤ) < 1 := by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  exact lt_of_le_of_lt hx hlt

def locIntPowAdd (v₀ : New.FinPlace F) (n : ℕ) : AddSubgroup (New.LocInt v₀) where
  carrier := {r | Valued.v (r : New.LocField v₀) ≤ WithZero.exp (-(n : ℤ))}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change Valued.v ((a : New.LocField v₀) + b) ≤ _
    exact (Valuation.map_add _ _ _).trans (max_le ha hb)
  neg_mem' {a} ha := by change Valued.v (-(a : New.LocField v₀)) ≤ _; simpa using ha

omit [IsTotallyReal F] in
lemma locInt_quot_pow_finite (v₀ : New.FinPlace F) [Fintype (New.ResField v₀)] (k : ℕ) :
    Finite (New.LocInt v₀ ⧸ locIntPowAdd v₀ k) := by
  let ϖ : New.LocField v₀ := New.uniformizer v₀
  have hϖ_ne : ϖ ≠ 0 := Valued.v.zero_iff.not.mp (by rw [New.v_uniformizer]; simp)
  have hS0 : Finite (New.LocInt v₀ ⧸ locIntPowAdd v₀ 0) := by
    have htop : locIntPowAdd v₀ 0 = ⊤ :=
      eq_top_iff.mpr fun r _ ↦ by simpa [locIntPowAdd] using New.mem_LocInt.mp r.property
    have : Subsingleton (New.LocInt v₀ ⧸ locIntPowAdd v₀ 0) :=
      ⟨fun a b ↦ Quotient.inductionOn₂' a b fun x y ↦ QuotientAddGroup.eq.mpr (htop ▸ trivial)⟩
    exact Finite.of_subsingleton
  have hS1 : Finite (New.LocInt v₀ ⧸ locIntPowAdd v₀ 1) := by
    let e : (New.LocInt v₀ ⧸ locIntPowAdd v₀ 1) ≃+ New.ResField v₀ :=
      QuotientAddGroup.quotientAddEquivOfEq (by
        ext r
        change Valued.v (r : New.LocField v₀) ≤ WithZero.exp (-1 : ℤ) ↔
          r ∈ (IsLocalRing.residue (New.LocInt v₀)).toAddMonoidHom.ker
        change Valued.v (r : New.LocField v₀) ≤ WithZero.exp (-1 : ℤ) ↔
          IsLocalRing.residue (New.LocInt v₀) r = 0
        rw [residue_eq_zero_iff_v_lt_one, v_lt_one_iff_le_exp_neg_one]) |>.trans
        (QuotientAddGroup.quotientKerEquivOfSurjective
          (IsLocalRing.residue (New.LocInt v₀)).toAddMonoidHom IsLocalRing.residue_surjective)
    exact Finite.of_equiv _ e.symm.toEquiv
  induction k with
  | zero => exact hS0
  | succ n ih =>
    have hle : locIntPowAdd v₀ (n + 1) ≤ locIntPowAdd v₀ n := fun r hr ↦
      le_trans hr (WithZero.exp_le_exp.mpr (by omega))
    let q_hom : (New.LocInt v₀ ⧸ locIntPowAdd v₀ (n + 1)) →+ (New.LocInt v₀ ⧸ locIntPowAdd v₀ n) :=
      QuotientAddGroup.map (locIntPowAdd v₀ (n + 1)) (locIntPowAdd v₀ n) (AddMonoidHom.id _) hle
    have hker_fin : Finite q_hom.ker := by
      let φ : q_hom.ker →+ (New.LocInt v₀ ⧸ locIntPowAdd v₀ 1) :=
        { toFun := fun z ↦ QuotientAddGroup.mk ⟨ϖ⁻¹ ^ n * (Quotient.out z.1 : New.LocInt v₀).1, by
            rw [New.mem_LocInt, map_mul, map_pow, map_inv₀, New.v_uniformizer]
            have hz : Quotient.out z.1 ∈ locIntPowAdd v₀ n := by
              have hz' : q_hom (QuotientAddGroup.mk (Quotient.out z.1)) = 0 := by
                rw [QuotientAddGroup.out_eq']; exact z.2
              have hz'' : (QuotientAddGroup.mk (Quotient.out z.1) : New.LocInt v₀ ⧸ locIntPowAdd v₀ n) = 0 := hz'
              exact (qag_eq_zero_iff (locIntPowAdd v₀ n) _).mp hz''
            change Valued.v ((Quotient.out z.1 : New.LocInt v₀) : New.LocField v₀) ≤ WithZero.exp (-(n : ℤ)) at hz
            calc (WithZero.exp (-1 : ℤ))⁻¹ ^ n * Valued.v _
                ≤ WithZero.exp (n : ℤ) * WithZero.exp (-(n : ℤ)) := by
                  rw [← WithZero.exp_neg, neg_neg, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_one]
                  exact mul_le_mul_of_nonneg_left hz zero_le
              _ = 1 := by rw [← WithZero.exp_add]; simp⟩
          map_zero' := by
            rw [qag_eq_zero_iff]
            have h0 : Quotient.out (0 : q_hom.ker).1 ∈ locIntPowAdd v₀ (n + 1) :=
              (qag_eq_zero_iff (locIntPowAdd v₀ (n + 1)) _).mp (QuotientAddGroup.out_eq' (0 : q_hom.ker).1)
            change Valued.v (ϖ⁻¹ ^ n * (Quotient.out (0 : q_hom.ker).1 : New.LocInt v₀).1) ≤ WithZero.exp (-1 : ℤ)
            rw [map_mul, map_pow, map_inv₀, New.v_uniformizer]
            calc (WithZero.exp (-1 : ℤ))⁻¹ ^ n * Valued.v _
                ≤ WithZero.exp (n : ℤ) * WithZero.exp (-((n + 1 : ℕ) : ℤ)) := by
                  rw [← WithZero.exp_neg, neg_neg, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_one]
                  exact mul_le_mul_of_nonneg_left h0 zero_le
              _ = WithZero.exp (-1 : ℤ) := by rw [← WithZero.exp_add]; congr 1; omega
          map_add' := fun a b ↦ by
            rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq]
            change Valued.v (-(ϖ⁻¹ ^ n * (Quotient.out (a + b).1 : New.LocInt v₀).1) +
              (ϖ⁻¹ ^ n * (Quotient.out a.1 : New.LocInt v₀).1 +
               ϖ⁻¹ ^ n * (Quotient.out b.1 : New.LocInt v₀).1)) ≤ WithZero.exp (-1 : ℤ)
            have hdiff : Valued.v ((-(Quotient.out (a + b).1 : New.LocInt v₀).1) +
                ((Quotient.out a.1 : New.LocInt v₀).1 + (Quotient.out b.1 : New.LocInt v₀).1)) ≤
                WithZero.exp (-((n + 1 : ℕ) : ℤ)) := by
              have hq : (QuotientAddGroup.mk (-(Quotient.out (a + b).1) +
                  (Quotient.out a.1 + Quotient.out b.1) : New.LocInt v₀) :
                  New.LocInt v₀ ⧸ locIntPowAdd v₀ (n + 1)) = 0 := by
                rw [QuotientAddGroup.mk_add, QuotientAddGroup.mk_neg, QuotientAddGroup.mk_add,
                  QuotientAddGroup.out_eq', QuotientAddGroup.out_eq', QuotientAddGroup.out_eq',
                  AddSubgroup.coe_add, neg_add_cancel]
              exact (qag_eq_zero_iff (locIntPowAdd v₀ (n + 1)) _).mp hq
            have hfactor : -(ϖ⁻¹ ^ n * (Quotient.out (a + b).1 : New.LocInt v₀).1) +
                (ϖ⁻¹ ^ n * (Quotient.out a.1 : New.LocInt v₀).1 +
                 ϖ⁻¹ ^ n * (Quotient.out b.1 : New.LocInt v₀).1) =
                ϖ⁻¹ ^ n * (-(Quotient.out (a + b).1 : New.LocInt v₀).1 +
                  ((Quotient.out a.1 : New.LocInt v₀).1 + (Quotient.out b.1 : New.LocInt v₀).1)) := by ring
            rw [hfactor, map_mul, map_pow, map_inv₀, New.v_uniformizer]
            calc (WithZero.exp (-1 : ℤ))⁻¹ ^ n * Valued.v _
                ≤ WithZero.exp (n : ℤ) * WithZero.exp (-((n + 1 : ℕ) : ℤ)) := by
                  rw [← WithZero.exp_neg, neg_neg, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_one]
                  exact mul_le_mul_of_nonneg_left hdiff zero_le
              _ = WithZero.exp (-1 : ℤ) := by rw [← WithZero.exp_add]; congr 1; omega }
      have hφ_inj : Function.Injective φ := by
        intro a b hab
        have hab' : φ (a - b) = 0 := by rw [map_sub, hab, sub_self]
        have hz := (qag_eq_zero_iff (locIntPowAdd v₀ 1) _).mp hab'
        change Valued.v (ϖ⁻¹ ^ n * (Quotient.out (a - b).1 : New.LocInt v₀).1) ≤ WithZero.exp (-1 : ℤ) at hz
        have hmul : Valued.v (Quotient.out (a - b).1 : New.LocInt v₀).1 ≤ WithZero.exp (-((n + 1 : ℕ) : ℤ)) := by
          have hpow : Valued.v (ϖ ^ n * (ϖ⁻¹ ^ n * (Quotient.out (a - b).1 : New.LocInt v₀).1)) =
              Valued.v (Quotient.out (a - b).1 : New.LocInt v₀).1 := by
            rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hϖ_ne, one_pow, one_mul]
          rw [← hpow, map_mul, map_pow, New.v_uniformizer]
          calc (WithZero.exp (-1 : ℤ)) ^ n * Valued.v _
              ≤ WithZero.exp (-(n : ℤ)) * WithZero.exp (-1 : ℤ) := by
                rw [← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one]
                exact mul_le_mul_of_nonneg_left hz zero_le
            _ = WithZero.exp (-((n + 1 : ℕ) : ℤ)) := by rw [← WithZero.exp_add]; congr 1; omega
        have h0 : (a - b).1 = 0 := by
          rw [← QuotientAddGroup.out_eq' (a - b).1]
          exact (qag_eq_zero_iff (locIntPowAdd v₀ (n + 1)) _).mpr hmul
        exact sub_eq_zero.mp (Subtype.ext h0)
      exact Finite.of_injective φ hφ_inj
    have hq_surj : Function.Surjective q_hom := fun y ↦ by
      induction y using Quotient.inductionOn' with | _ y => exact ⟨QuotientAddGroup.mk y, rfl⟩
    let _ := hker_fin
    let _ := ih
    let s := Function.surjInv hq_surj
    have hs : ∀ y, q_hom (s y) = y := Function.surjInv_eq hq_surj
    let inj : (New.LocInt v₀ ⧸ locIntPowAdd v₀ (n + 1)) → (New.LocInt v₀ ⧸ locIntPowAdd v₀ n) × q_hom.ker :=
      fun z ↦ (q_hom z, ⟨z - s (q_hom z), by rw [AddMonoidHom.mem_ker, map_sub, hs, sub_self]⟩)
    refine Finite.of_injective inj fun z₁ z₂ h ↦ ?_
    have h1 : q_hom z₁ = q_hom z₂ := congrArg Prod.fst h
    have h2 : z₁ - s (q_hom z₁) = z₂ - s (q_hom z₂) := congrArg (fun p ↦ p.2.1) h
    rw [h1] at h2
    exact sub_left_inj.mp h2

lemma card_quot_add_mul {G : Type*} [AddCommGroup G] (H K : AddSubgroup G) (hle : H ≤ K)
    [Finite (G ⧸ K)] [Finite (K ⧸ H.addSubgroupOf K)] :
    Finite (G ⧸ H) ∧
      Nat.card (G ⧸ H) = Nat.card (K ⧸ H.addSubgroupOf K) * Nat.card (G ⧸ K) := by
  let qK := H.addSubgroupOf K
  let s : (G ⧸ K) → G := Quotient.out
  have hs (y : G ⧸ K) : (QuotientAddGroup.mk (s y) : G ⧸ K) = y := QuotientAddGroup.out_eq' y
  let q : (G ⧸ H) →+ (G ⧸ K) := QuotientAddGroup.map H K (AddMonoidHom.id G) hle
  have hmem (z : G ⧸ H) : Quotient.out z - s (q z) ∈ K := by
    rw [← qag_eq_zero_iff K, QuotientAddGroup.mk_sub, hs]
    have hq : (QuotientAddGroup.mk (Quotient.out z) : G ⧸ K) = q z := by
      change q (QuotientAddGroup.mk (Quotient.out z)) = q z
      rw [QuotientAddGroup.out_eq']
    rw [hq, sub_self]
  let e : (G ⧸ H) ≃ (K ⧸ qK) × (G ⧸ K) :=
    { toFun := fun z ↦ (QuotientAddGroup.mk ⟨Quotient.out z - s (q z), hmem z⟩, q z)
      invFun := fun p ↦ QuotientAddGroup.mk (s p.2 + p.1.out.1)
      left_inv := fun z ↦ by
        let w : K := ⟨Quotient.out z - s (q z), hmem z⟩
        let mw : K ⧸ qK := QuotientAddGroup.mk w
        have hdiff : mw.out - w ∈ qK := by
          rw [← qag_eq_zero_iff qK]
          change (QuotientAddGroup.mk (mw.out - w) : K ⧸ qK) = 0
          rw [QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq', sub_self]
        rw [AddSubgroup.mem_addSubgroupOf] at hdiff
        have hH : -(Quotient.out z) + (s (q z) + mw.out.1) ∈ H := by
          have heq : -(Quotient.out z) + (s (q z) + mw.out.1) = (mw.out - w : K).1 := by
            change -(Quotient.out z) + (s (q z) + mw.out.1) = mw.out.1 - (Quotient.out z - s (q z))
            abel
          rw [heq]; exact hdiff
        calc QuotientAddGroup.mk (s (q z) + mw.out.1)
            = QuotientAddGroup.mk (Quotient.out z) := (QuotientAddGroup.eq.mpr hH).symm
          _ = z := QuotientAddGroup.out_eq' z
      right_inv := fun ⟨w, y⟩ ↦ by
        let x : G := s y + w.out.1
        have hqx : q (QuotientAddGroup.mk x) = y := by
          change (QuotientAddGroup.mk (s y + w.out.1) : G ⧸ K) = y
          rw [QuotientAddGroup.mk_add, hs]
          have hw0 : (QuotientAddGroup.mk w.out.1 : G ⧸ K) = 0 :=
            (qag_eq_zero_iff K w.out.1).mpr w.out.2
          rw [hw0, add_zero]
        have hH1 : (QuotientAddGroup.mk x : G ⧸ H).out - x ∈ H := by
          rw [← qag_eq_zero_iff H, QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq', sub_self]
        have hw_sub : (QuotientAddGroup.mk ⟨(QuotientAddGroup.mk x : G ⧸ H).out - s (q (QuotientAddGroup.mk x)),
            hmem _⟩ : K ⧸ qK) = w := by
          calc (QuotientAddGroup.mk ⟨(QuotientAddGroup.mk x : G ⧸ H).out - s (q (QuotientAddGroup.mk x)),
                hmem _⟩ : K ⧸ qK)
              = QuotientAddGroup.mk w.out := by
                rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
                have heq : (-⟨(QuotientAddGroup.mk x : G ⧸ H).out - s (q (QuotientAddGroup.mk x)),
                    hmem _⟩ + w.out : K).1 = -((QuotientAddGroup.mk x : G ⧸ H).out - x) := by
                  change -((QuotientAddGroup.mk x : G ⧸ H).out - s (q (QuotientAddGroup.mk x))) + w.out.1 =
                    -((QuotientAddGroup.mk x : G ⧸ H).out - (s y + w.out.1))
                  rw [hqx]; abel
                rw [heq]; exact H.neg_mem hH1
            _ = w := QuotientAddGroup.out_eq' w
        exact Prod.ext hw_sub hqx }
  exact ⟨Finite.of_equiv _ e.symm, by rw [Nat.card_congr e, Nat.card_prod]⟩

end DivAlgLocalOrder

end Lib.HilbertGalois.LDM
